import Magnetite.Wasm.Binary
import Magnetite.Compiler.Spec
import Magnetite.Proofs.Leb128

/-
  Magnetite Milestone 1 — Complete Binary Module Round-Trip Proof.

  Proves that for every supported `MiniIR` module `m`, decoding the directly
  emitted `.wasm` bytes recovers the exact intended `Wasm.Module` structure,
  including all sections, integer encodings, export names, locals, and instructions.
-/

namespace Magnetite.Proofs.BinaryRoundTrip

open Magnetite.MiniIR
open Magnetite.Wasm
open Magnetite.Wasm.Binary
open Magnetite.Compiler
open Magnetite.Proofs.Leb128

theorem decodeValType_encodeValType (vt : ValType) (rest : List UInt8) :
    decodeValType (encodeValType vt :: rest) = some (vt, rest) := by
  cases vt <;> rfl

theorem decodeBlockType_encodeBlockType (bt : BlockType) (rest : List UInt8) :
    decodeBlockType (encodeBlockType bt :: rest) = some (bt, rest) := by
  cases bt with
  | empty => rfl
  | val vt => cases vt <;> rfl

theorem decodeBinOp_encodeBinOp (op : Wasm.BinOp) :
    decodeBinOp (encodeBinOp op) = some op := by
  cases op <;> rfl

private theorem uint32_ofNat_toNat_lt {n : Nat} (hn : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt hn

/-- General vector round-trip lemma. -/
theorem decodeVecAux_flatMap {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (P : α → Prop)
    (hitem : ∀ x rest, P x → dec (enc x ++ rest) = some (x, rest))
    (xs : List α) (hxs : ∀ x ∈ xs, P x) (rest : List UInt8) :
    decodeVecAux dec xs.length (xs.flatMap enc ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeVecAux,
                 Option.bind_eq_bind]
      have hx : P x := hxs x (by simp)
      rw [hitem x (xs.flatMap enc ++ rest) hx]
      simp only [Option.bind_some]
      rw [ih (fun y hy => hxs y (by simp [hy]))]
      rfl

theorem decodeVec_encodeVec {α : Type}
    (enc : α → List UInt8) (dec : List UInt8 → Option (α × List UInt8))
    (P : α → Prop)
    (hitem : ∀ x rest, P x → dec (enc x ++ rest) = some (x, rest))
    (xs : List α) (hlen : xs.length < 4294967296) (hxs : ∀ x ∈ xs, P x) (rest : List UInt8) :
    decodeVec dec (encodeVec enc xs ++ rest) = some (xs, rest) := by
  unfold decodeVec encodeVec
  rw [List.append_assoc, decodeU32_encodeU32]
  simp only [Option.bind_eq_bind, Option.bind_some, uint32_ofNat_toNat_lt hlen]
  exact decodeVecAux_flatMap enc dec P hitem xs hxs rest

/- Predicate asserting all local indices in an instruction list fit in `u32`. -/
mutual
  def instrU32Ok : Instr → Prop
    | .i32Const _ => True
    | .localGet idx => idx < 4294967296
    | .localSet idx => idx < 4294967296
    | .binop _ => True
    | .ifElse _ t e => instrsU32Ok t ∧ instrsU32Ok e

  def instrsU32Ok : List Instr → Prop
    | [] => True
    | i :: is => instrU32Ok i ∧ instrsU32Ok is
end

private theorem binOp_opcode_disjoint (op : Wasm.BinOp) :
    encodeBinOp op ≠ opEnd ∧ encodeBinOp op ≠ opElse ∧ encodeBinOp op ≠ opI32Const ∧
    encodeBinOp op ≠ opLocalGet ∧ encodeBinOp op ≠ opLocalSet ∧ encodeBinOp op ≠ opIf := by
  cases op <;> decide

/-- Instruction sequence decoding recovers the exact AST for any sufficient fuel. -/
theorem decodeInstrsFuel_encodeInstrs :
    ∀ (instrs : List Instr) (term : UInt8) (rest : List UInt8) (fuel : Nat),
      instrsU32Ok instrs →
      (term = opEnd ∨ term = opElse) →
      (encodeInstrs instrs).length + 1 ≤ fuel →
      decodeInstrsFuel fuel (encodeInstrs instrs ++ term :: rest) = some (instrs, term, rest) := by
  intro instrs term rest fuel hok hterm hfuel
  induction fuel generalizing instrs term rest with
  | zero => omega
  | succ fuel ih =>
      cases instrs with
      | nil =>
          simp only [encodeInstrs, List.nil_append, decodeInstrsFuel]
          rcases hterm with rfl | rfl <;> rfl
      | cons instr tail =>
          rcases hok with ⟨hiok, htok⟩
          cases instr with
          | i32Const v =>
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc] at hfuel ⊢
              simp only [decodeInstrsFuel]
              have hne1 : (opI32Const == opEnd || opI32Const == opElse) = false := by decide
              have heq : (opI32Const == opI32Const) = true := by decide
              simp only [hne1, heq, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
              rw [decodeS32_encodeS32 v (encodeInstrs tail ++ term :: rest)]
              simp only [Option.bind_some]
              have hlen_v := encodeS32_length_bounds v
              have hfuel' : (encodeInstrs tail).length + 1 ≤ fuel := by
                simp only [List.length_cons, List.length_append] at hfuel
                omega
              rw [ih tail term rest htok hterm hfuel']
              rfl
          | localGet idx =>
              simp only [instrU32Ok] at hiok
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc] at hfuel ⊢
              simp only [decodeInstrsFuel]
              have hne1 : (opLocalGet == opEnd || opLocalGet == opElse) = false := by decide
              have hne2 : (opLocalGet == opI32Const) = false := by decide
              have heq : (opLocalGet == opLocalGet) = true := by decide
              simp only [hne1, hne2, heq, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
              rw [decodeU32_encodeU32 (UInt32.ofNat idx) (encodeInstrs tail ++ term :: rest)]
              simp only [Option.bind_some, uint32_ofNat_toNat_lt hiok]
              have hfuel' : (encodeInstrs tail).length + 1 ≤ fuel := by
                simp only [List.length_cons, List.length_append] at hfuel
                omega
              rw [ih tail term rest htok hterm hfuel']
              rfl
          | localSet idx =>
              simp only [instrU32Ok] at hiok
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc] at hfuel ⊢
              simp only [decodeInstrsFuel]
              have hne1 : (opLocalSet == opEnd || opLocalSet == opElse) = false := by decide
              have hne2 : (opLocalSet == opI32Const) = false := by decide
              have hne3 : (opLocalSet == opLocalGet) = false := by decide
              have heq : (opLocalSet == opLocalSet) = true := by decide
              simp only [hne1, hne2, hne3, heq, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind]
              rw [decodeU32_encodeU32 (UInt32.ofNat idx) (encodeInstrs tail ++ term :: rest)]
              simp only [Option.bind_some, uint32_ofNat_toNat_lt hiok]
              have hfuel' : (encodeInstrs tail).length + 1 ≤ fuel := by
                simp only [List.length_cons, List.length_append] at hfuel
                omega
              rw [ih tail term rest htok hterm hfuel']
              rfl
          | binop op =>
              simp only [encodeInstrs, encodeInstr, List.singleton_append] at hfuel ⊢
              simp only [List.cons_append, decodeInstrsFuel]
              have hd := binOp_opcode_disjoint op
              have hne1 : (encodeBinOp op == opEnd || encodeBinOp op == opElse) = false := by
                cases op <;> decide
              have hne2 : (encodeBinOp op == opI32Const) = false := by cases op <;> decide
              have hne3 : (encodeBinOp op == opLocalGet) = false := by cases op <;> decide
              have hne4 : (encodeBinOp op == opLocalSet) = false := by cases op <;> decide
              have hne5 : (encodeBinOp op == opIf) = false := by cases op <;> decide
              simp only [hne1, hne2, hne3, hne4, hne5, Bool.false_eq_true, ↓reduceIte,
                         decodeBinOp_encodeBinOp, Option.bind_eq_bind]
              have hfuel' : (encodeInstrs tail).length + 1 ≤ fuel := by
                simp only [List.length_cons] at hfuel
                omega
              rw [ih tail term rest htok hterm hfuel']
              rfl
          | ifElse bt t e =>
              rcases hiok with ⟨ht_ok, he_ok⟩
              simp only [encodeInstrs, encodeInstr, List.cons_append, List.append_assoc,
                         List.nil_append] at hfuel ⊢
              simp only [decodeInstrsFuel]
              have hne1 : (opIf == opEnd || opIf == opElse) = false := by decide
              have hne2 : (opIf == opI32Const) = false := by decide
              have hne3 : (opIf == opLocalGet) = false := by decide
              have hne4 : (opIf == opLocalSet) = false := by decide
              have heq : (opIf == opIf) = true := by decide
              simp only [hne1, hne2, hne3, hne4, heq, Bool.false_eq_true, ↓reduceIte,
                         Option.bind_eq_bind]
              rw [decodeBlockType_encodeBlockType bt]
              simp only [Option.bind_some]
              have hfuel_t : (encodeInstrs t).length + 1 ≤ fuel := by
                simp only [List.length_cons, List.length_append] at hfuel; omega
              have hfuel_e : (encodeInstrs e).length + 1 ≤ fuel := by
                simp only [List.length_cons, List.length_append] at hfuel; omega
              have hfuel_tail : (encodeInstrs tail).length + 1 ≤ fuel := by
                simp only [List.length_cons, List.length_append] at hfuel; omega
              rw [ih t opElse (encodeInstrs e ++ opEnd :: (encodeInstrs tail ++ term :: rest))
                     ht_ok (Or.inr rfl) hfuel_t]
              simp only [Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [ih e opEnd (encodeInstrs tail ++ term :: rest) he_ok (Or.inl rfl) hfuel_e]
              simp only [Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              rw [ih tail term rest htok hterm hfuel_tail]
              rfl

theorem decodeExpr_encodeInstrs (instrs : List Instr) (hok : instrsU32Ok instrs) :
    decodeExpr (encodeInstrs instrs ++ [opEnd]) = some (instrs, []) := by
  unfold decodeExpr
  have hfuel : (encodeInstrs instrs).length + 1 ≤ (encodeInstrs instrs ++ [opEnd]).length + 1 := by
    simp
  have hdec := decodeInstrsFuel_encodeInstrs instrs opEnd [] ((encodeInstrs instrs ++ [opEnd]).length + 1)
                 hok (Or.inl rfl) hfuel
  simp only [Option.bind_eq_bind, hdec, Option.bind_some, beq_self_eq_true, ↓reduceIte]

theorem decodeFuncType_encodeFuncType (ft : FuncType) (rest : List UInt8)
    (hp : ft.params.length < 4294967296) (hr : ft.results.length < 4294967296) :
    decodeFuncType (encodeFuncType ft ++ rest) = some (ft, rest) := by
  unfold encodeFuncType decodeFuncType
  simp only [List.cons_append, List.append_assoc, bne_self_eq_false, Bool.false_eq_true,
             ↓reduceIte, Option.bind_eq_bind]
  rw [decodeVec_encodeVec (fun t => [encodeValType t]) decodeValType (fun _ => True)
        (fun vt r _ => decodeValType_encodeValType vt r) ft.params hp (fun _ _ => trivial)]
  simp only [Option.bind_some]
  rw [decodeVec_encodeVec (fun t => [encodeValType t]) decodeValType (fun _ => True)
        (fun vt r _ => decodeValType_encodeValType vt r) ft.results hr (fun _ _ => trivial)]
  rfl

theorem decodeExport_encodeExport (ex : Export) (rest : List UInt8)
    (hname : ex.name.length < 4294967296)
    (hidx : match ex.desc with | .func idx => idx < 4294967296) :
    decodeExport (encodeExport ex ++ rest) = some (ex, rest) := by
  rcases ex with ⟨name, desc⟩
  cases desc with
  | func idx =>
      simp only at hidx
      unfold encodeExport decodeExport
      simp only [List.append_assoc, List.cons_append, Option.bind_eq_bind]
      rw [decodeU32_encodeU32 (UInt32.ofNat name.length)]
      simp only [Option.bind_some, uint32_ofNat_toNat_lt hname]
      have hle : ¬(name.length > (name ++ tagExportFunc :: (encodeU32 (UInt32.ofNat idx) ++ rest)).length) := by
        simp
      simp only [hle, ↓reduceIte, List.take_left, List.drop_left, bne_self_eq_false,
                 Bool.false_eq_true]
      rw [decodeU32_encodeU32 (UInt32.ofNat idx) rest]
      simp only [Option.bind_some, uint32_ofNat_toNat_lt hidx]

theorem decodeLocalGroup_encodeLocalGroup (g : Nat × ValType) (rest : List UInt8)
    (hcnt : g.1 < 4294967296) :
    decodeLocalGroup (encodeLocalGroup g ++ rest) = some (g, rest) := by
  rcases g with ⟨cnt, vt⟩
  unfold encodeLocalGroup decodeLocalGroup
  simp only [List.append_assoc, List.singleton_append, Option.bind_eq_bind]
  rw [decodeU32_encodeU32 (UInt32.ofNat cnt)]
  simp only [Option.bind_some, uint32_ofNat_toNat_lt hcnt, decodeValType_encodeValType]

theorem decodeCodeBody_encodeCodeBody (cb : CodeBody) (rest : List UInt8)
    (hlocLen : cb.locals.length < 4294967296)
    (hlocCnt : ∀ g ∈ cb.locals, g.1 < 4294967296)
    (hinstrs : instrsU32Ok cb.body)
    (hbodyLen : (encodeVec encodeLocalGroup cb.locals ++ encodeInstrs cb.body ++ [opEnd]).length < 4294967296) :
    decodeCodeBody (encodeCodeBody cb ++ rest) = some (cb, rest) := by
  unfold encodeCodeBody decodeCodeBody
  dsimp only
  let bodyBytes := encodeVec encodeLocalGroup cb.locals ++ encodeInstrs cb.body ++ [opEnd]
  have hrew : (encodeU32 (UInt32.ofNat bodyBytes.length) ++ bodyBytes) ++ rest =
      encodeU32 (UInt32.ofNat bodyBytes.length) ++ (bodyBytes ++ rest) := List.append_assoc _ _ _
  change (do
    let p ← decodeU32 ((encodeU32 (UInt32.ofNat bodyBytes.length) ++ bodyBytes) ++ rest)
    match p with
    | (size, rest1) =>
      if size.toNat > rest1.length then none
      else do
        let p2 ← decodeVec decodeLocalGroup (rest1.take size.toNat)
        let p3 ← decodeExpr p2.2
        if p3.2.isEmpty then some ({ locals := p2.1, body := p3.1 }, rest1.drop size.toNat) else none) =
    some (cb, rest)
  rw [hrew]
  simp only [Option.bind_eq_bind]
  rw [decodeU32_encodeU32 (UInt32.ofNat bodyBytes.length)]
  have hbl : (UInt32.ofNat bodyBytes.length).toNat = bodyBytes.length := uint32_ofNat_toNat_lt hbodyLen
  simp only [Option.bind_some, hbl]
  have hle : ¬(bodyBytes.length > (bodyBytes ++ rest).length) := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]
  simp only [bodyBytes, List.append_assoc]
  rw [decodeVec_encodeVec encodeLocalGroup decodeLocalGroup (fun g => g.1 < 4294967296)
        (fun g r hg => decodeLocalGroup_encodeLocalGroup g r hg) cb.locals hlocLen hlocCnt]
  simp only [Option.bind_some]
  rw [decodeExpr_encodeInstrs cb.body hinstrs]
  simp

theorem decodeSectionFrame_encodeSection (sid : UInt8) (payload rest : List UInt8)
    (hlen : payload.length < 4294967296) :
    decodeSectionFrame (encodeSection sid payload ++ rest) = some (sid, payload, rest) := by
  unfold encodeSection decodeSectionFrame
  simp only [List.cons_append, List.append_assoc, Option.bind_eq_bind]
  rw [decodeU32_encodeU32 (UInt32.ofNat payload.length)]
  simp only [Option.bind_some, uint32_ofNat_toNat_lt hlen]
  have hle : ¬(payload.length > (payload ++ rest).length) := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]

/-! ### Byte-Length Bounds for Compiled Expressions and Modules -/

/-- Each AST node emits at most 6 bytes of Wasm bytecode. -/
theorem emitExprBytes_length_le (e : MiniIR.Expr) (bs : List UInt8)
    (h : emitExprBytes e = some bs) :
    bs.length ≤ 6 * nodeCount e := by
  induction e generalizing bs with
  | const v =>
      simp [emitExprBytes] at h
      subst h
      have hb := encodeS32_length_bounds v
      simp [nodeCount]; omega
  | localGet idx =>
      simp [emitExprBytes] at h
      subst h
      have hb := encodeU32_length_bounds (UInt32.ofNat idx)
      simp [nodeCount]; omega
  | localLet idx val body ihv ihb =>
      simp only [emitExprBytes, Option.bind_eq_bind] at h
      cases hv : emitExprBytes val with
      | none => simp [hv] at h
      | some vb =>
          simp only [hv, Option.bind_some] at h
          cases hb : emitExprBytes body with
          | none => simp [hb] at h
          | some bb =>
              simp only [hb, Option.bind_some, Option.some.injEq] at h
              subst h
              have h1 := ihv vb hv
              have h2 := ihb bb hb
              have hidx := encodeU32_length_bounds (UInt32.ofNat idx)
              simp only [nodeCount, List.length_append, List.length_cons]
              omega
  | binary op l r ihl ihr =>
      simp only [emitExprBytes, Option.bind_eq_bind] at h
      cases hl : emitExprBytes l with
      | none => simp [hl] at h
      | some lb =>
          simp only [hl, Option.bind_some] at h
          cases hr : emitExprBytes r with
          | none => simp [hr] at h
          | some rb =>
              simp only [hr, Option.bind_some] at h
              cases hop : compileBinOp op with
              | none => simp [hop] at h
              | some wop =>
                  simp only [hop, Option.bind_some, Option.some.injEq] at h
                  subst h
                  have h1 := ihl lb hl
                  have h2 := ihr rb hr
                  simp only [nodeCount, List.length_append, List.length_cons, List.length_nil]
                  omega
  | ifElse c t e ihc iht ihe =>
      simp only [emitExprBytes, Option.bind_eq_bind] at h
      cases hc : emitExprBytes c with
      | none => simp [hc] at h
      | some cb =>
          simp only [hc, Option.bind_some] at h
          cases ht : emitExprBytes t with
          | none => simp [ht] at h
          | some tb =>
              simp only [ht, Option.bind_some] at h
              cases he : emitExprBytes e with
              | none => simp [he] at h
              | some eb =>
                  simp only [he, Option.bind_some, Option.some.injEq] at h
                  subst h
                  have h1 := ihc cb hc
                  have h2 := iht tb ht
                  have h3 := ihe eb he
                  simp only [nodeCount, List.length_append, List.length_cons, List.length_nil]
                  omega
  | unsupported _ =>
      simp [emitExprBytes] at h

theorem instrsU32Ok_append (xs ys : List Instr) :
    instrsU32Ok xs → instrsU32Ok ys → instrsU32Ok (xs ++ ys) := by
  intro hx hy
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
      rcases hx with ⟨hx1, hxs⟩
      exact ⟨hx1, ih hxs⟩

theorem compileExpr_instrsU32Ok (totalLocals : Nat) (htot : totalLocals < 4294967296)
    (e : MiniIR.Expr) (instrs : List Instr)
    (hwf : ExprWellFormed totalLocals e)
    (hcomp : compileExpr e = some instrs) :
    instrsU32Ok instrs := by
  induction e generalizing instrs with
  | const v =>
      simp [compileExpr] at hcomp; subst hcomp; exact ⟨trivial, trivial⟩
  | localGet idx =>
      simp [ExprWellFormed, exprWellFormedB] at hwf
      simp [compileExpr] at hcomp; subst hcomp
      exact ⟨by simp [instrU32Ok]; omega, trivial⟩
  | localLet idx val body ihv ihb =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hidx, hval⟩, hbody⟩
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hv : compileExpr val with
      | none => simp [hv] at hcomp
      | some vi =>
          simp only [hv, Option.bind_some] at hcomp
          cases hb : compileExpr body with
          | none => simp [hb] at hcomp
          | some bi =>
              simp only [hb, Option.bind_some, Option.some.injEq] at hcomp
              subst hcomp
              exact instrsU32Ok_append _ _
                (instrsU32Ok_append _ _ (ihv vi hval hv) ⟨by simp [instrU32Ok]; omega, trivial⟩)
                (ihb bi hbody hb)
  | binary op l r ihl ihr =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨_, hl⟩, hr⟩
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcl : compileExpr l with
      | none => simp [hcl] at hcomp
      | some li =>
          simp only [hcl, Option.bind_some] at hcomp
          cases hcr : compileExpr r with
          | none => simp [hcr] at hcomp
          | some ri =>
              simp only [hcr, Option.bind_some] at hcomp
              cases hop : compileBinOp op with
              | none => simp [hop] at hcomp
              | some wop =>
                  simp only [hop, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  exact instrsU32Ok_append _ _
                    (instrsU32Ok_append _ _ (ihl li hl hcl) (ihr ri hr hcr))
                    ⟨trivial, trivial⟩
  | ifElse c t e ihc iht ihe =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hc, ht⟩, he⟩
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcc : compileExpr c with
      | none => simp [hcc] at hcomp
      | some ci =>
          simp only [hcc, Option.bind_some] at hcomp
          cases hct : compileExpr t with
          | none => simp [hct] at hcomp
          | some ti =>
              simp only [hct, Option.bind_some] at hcomp
              cases hce : compileExpr e with
              | none => simp [hce] at hcomp
              | some ei =>
                  simp only [hce, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  exact instrsU32Ok_append _ _ (ihc ci hc hcc)
                    ⟨⟨iht ti ht hct, ihe ei he hce⟩, trivial⟩
  | unsupported _ =>
      simp [ExprWellFormed, exprWellFormedB] at hwf

/--
  Complete Binary Module Round-Trip Theorem:
  For every supported `MiniIR` module `m`, if `compileToWasm m = some wm`, then
  decoding `encodeModule wm` recovers the exact `Wasm.Module` `wm` (and its total
  byte length is strictly bounded below 8192 bytes).
-/
theorem decodeModule_encodeModule_compiled
    (m : MiniIR.Module) (wm : Wasm.Module)
    (hcomp : compileToWasm m = some wm) :
    decodeModule (encodeModule wm) = some wm ∧ (encodeModule wm).length < 8192 := by
  have hsupp : SupportedModule m := (compileToWasm_isSome_iff m).mp (by simp [hcomp])
  rcases hsupp with ⟨hver, hfeat, f, hfs, hname, hpar, hloc, hres, hwf, hnod, hstk, hctl⟩
  unfold compileToWasm at hcomp
  have hnameB : isValidExportName f.name = true := hname
  have hwfB : exprWellFormedB (f.paramCount + f.localCount) f.body = true := hwf
  have hparN : ¬(f.paramCount > maxParams) := by omega
  have hlocN : ¬(f.localCount > maxExtraLocals) := by omega
  have hnodN : ¬(nodeCount f.body > maxExprNodes) := by omega
  have hstkN : ¬(stackDepth f.body > maxStackDepth) := by omega
  have hctlN : ¬(controlDepth f.body > maxControlDepth) := by omega
  simp only [hver, hfeat, hfs, hnameB, hparN, hlocN, hres, hwfB, hnodN, hstkN, hctlN,
             bne_self_eq_false, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hcomp
  unfold compileFunctionToWasm at hcomp
  cases hce : compileExpr f.body with
  | none => simp [hce] at hcomp
  | some bodyInstrs =>
      simp only [hce, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hcomp
      subst hcomp
      have hem : emitExprBytes f.body = some (encodeInstrs bodyInstrs) := by
        rw [emitExprBytes_eq_encodeInstrs, hce]; rfl
      have hbodyBytesLen : (encodeInstrs bodyInstrs).length ≤ 6 * maxExprNodes := by
        have hle := emitExprBytes_length_le f.body (encodeInstrs bodyInstrs) hem
        omega
      have hnameLen : f.name.length ≤ maxExportNameLen := by
        simp [ValidExportName, isValidExportName, Bool.and_eq_true] at hname
        exact hname.1.2
      have hinstrsOk : instrsU32Ok bodyInstrs :=
        compileExpr_instrsU32Ok (f.paramCount + f.localCount) (by unfold maxParams maxExtraLocals at *; omega)
          f.body bodyInstrs hwf hce
      let localGroups : List (Nat × ValType) :=
        if f.localCount == 0 then [] else [(f.localCount, .i32)]
      let ft : FuncType := { params := List.replicate f.paramCount .i32, results := [.i32] }
      let ex : Export := { name := f.name, desc := .func 0 }
      let cb : CodeBody := { locals := localGroups, body := bodyInstrs }
      let payType := encodeVec encodeFuncType [ft]
      let payFunc := encodeVec (fun idx => encodeU32 (UInt32.ofNat idx)) [0]
      let payExp := encodeVec encodeExport [ex]
      let payCode := encodeVec encodeCodeBody [cb]
      have hlgLen : (encodeVec encodeLocalGroup localGroups).length ≤ 8 := by
        by_cases hlc0 : (f.localCount == 0) = true
        · simp [localGroups, hlc0, encodeVec, encodeU32]
        · have hb := encodeU32_length_bounds (UInt32.ofNat f.localCount)
          have h1 : (encodeU32 (UInt32.ofNat 1)).length = 1 := rfl
          simp only [localGroups, hlc0, Bool.false_eq_true, ↓reduceIte, encodeVec, encodeLocalGroup,
                     List.flatMap_cons, List.flatMap_nil, List.append_nil,
                     List.length_append, List.length_cons, List.length_nil, Nat.zero_add, h1]
          omega
      have hcbBodyLen : (encodeVec encodeLocalGroup localGroups ++ encodeInstrs bodyInstrs ++ [opEnd]).length < 7000 := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        unfold maxExprNodes at hbodyBytesLen
        omega
      have hpayTypeLen : payType.length < 32 := by
        have hb := encodeU32_length_bounds (UInt32.ofNat f.paramCount)
        have h1 : (encodeU32 (UInt32.ofNat 1)).length = 1 := rfl
        have hflat : ((List.replicate f.paramCount ValType.i32).flatMap fun t => [encodeValType t]).length = f.paramCount := by
          induction f.paramCount with
          | zero => rfl
          | succ n ih => simp [List.replicate_succ, ih]
        simp only [payType, ft, encodeVec, encodeFuncType, List.flatMap_cons, List.flatMap_nil,
                   List.append_nil, List.length_append, List.length_cons, List.length_nil,
                   List.length_replicate, Nat.zero_add, hflat, h1]
        unfold maxParams at hpar
        omega
      have hpayFuncLen : payFunc.length < 16 := by
        simp [payFunc, encodeVec, encodeU32]
      have hpayExpLen : payExp.length < 128 := by
        have hb1 := encodeU32_length_bounds (UInt32.ofNat f.name.length)
        have h1 : (encodeU32 (UInt32.ofNat 1)).length = 1 := rfl
        have h0 : (encodeU32 (UInt32.ofNat 0)).length = 1 := rfl
        simp only [payExp, ex, encodeVec, encodeExport, List.flatMap_cons, List.flatMap_nil,
                   List.append_nil, List.length_append, List.length_cons, List.length_nil,
                   Nat.zero_add, h1, h0]
        unfold maxExportNameLen at hnameLen
        omega
      have hpayCodeLen : payCode.length < 7100 := by
        have h1 : (encodeU32 (UInt32.ofNat 1)).length = 1 := rfl
        have hcb_len : (encodeCodeBody cb).length ≤ 5 + (encodeVec encodeLocalGroup localGroups ++ encodeInstrs bodyInstrs ++ [opEnd]).length := by
          unfold encodeCodeBody
          rw [List.length_append]
          have hb := encodeU32_length_bounds
            (UInt32.ofNat (encodeVec encodeLocalGroup cb.locals ++ encodeInstrs cb.body ++ [opEnd]).length)
          dsimp [cb] at hb ⊢
          omega
        simp only [payCode, encodeVec, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                   List.length_append, List.length_cons, List.length_nil, Nat.zero_add, h1]
        omega
      constructor
      · unfold decodeModule encodeModule
        dsimp only
        simp only [List.append_assoc, Option.bind_eq_bind]
        have htake8 : (wasmMagicVersion ++
            (encodeSection secIdType payType ++
            (encodeSection secIdFunction payFunc ++
            (encodeSection secIdExport payExp ++
             encodeSection secIdCode payCode)))).take 8 = wasmMagicVersion := by
          change (wasmMagicVersion ++ _).take wasmMagicVersion.length = wasmMagicVersion
          exact List.take_left
        have hdrop8 : (wasmMagicVersion ++
            (encodeSection secIdType payType ++
            (encodeSection secIdFunction payFunc ++
            (encodeSection secIdExport payExp ++
             encodeSection secIdCode payCode)))).drop 8 =
            encodeSection secIdType payType ++
            (encodeSection secIdFunction payFunc ++
            (encodeSection secIdExport payExp ++
             encodeSection secIdCode payCode)) := by
          change (wasmMagicVersion ++ _).drop wasmMagicVersion.length = _
          exact List.drop_left
        change (if (wasmMagicVersion ++
            (encodeSection secIdType payType ++
            (encodeSection secIdFunction payFunc ++
            (encodeSection secIdExport payExp ++
             encodeSection secIdCode payCode)))).take 8 != wasmMagicVersion then none
          else _) = _
        rw [htake8]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hdrop8]
        rw [decodeSectionFrame_encodeSection secIdType payType _ (by omega)]
        simp only [Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdecType : decodeExact (decodeVec decodeFuncType) payType = some [ft] := by
          unfold decodeExact
          have h := decodeVec_encodeVec encodeFuncType decodeFuncType
            (fun t => t.params.length < 4294967296 ∧ t.results.length < 4294967296)
            (fun t r ht => decodeFuncType_encodeFuncType t r ht.1 ht.2)
            [ft] (by simp)
            (by intro t ht; simp at ht; subst ht; simp [ft]; unfold maxParams at hpar; omega)
            []
          simp only [List.append_nil] at h
          simp [payType, h]
        rw [hdecType]
        simp only [Option.bind_some]
        rw [decodeSectionFrame_encodeSection secIdFunction payFunc _ (by omega)]
        simp only [Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdecFunc : decodeExact (decodeVec decodeU32) payFunc = some [UInt32.ofNat 0] := by
          simp [decodeExact, payFunc, encodeVec, encodeU32, decodeVec, decodeU32, decodeU32Aux, decodeVecAux]
        rw [hdecFunc]
        simp only [Option.bind_some]
        rw [decodeSectionFrame_encodeSection secIdExport payExp _ (by omega)]
        simp only [Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdecExp : decodeExact (decodeVec decodeExport) payExp = some [ex] := by
          unfold decodeExact
          have h := decodeVec_encodeVec encodeExport decodeExport
            (fun e => e.name.length < 4294967296 ∧ match e.desc with | .func idx => idx < 4294967296)
            (fun e r he => decodeExport_encodeExport e r he.1 he.2)
            [ex] (by simp)
            (by intro e he; simp at he; subst he; simp [ex]; unfold maxExportNameLen at hnameLen; omega)
            []
          simp only [List.append_nil] at h
          simp [payExp, h]
        rw [hdecExp]
        simp only [Option.bind_some]
        rw [show encodeSection secIdCode payCode = encodeSection secIdCode payCode ++ [] by simp]
        rw [decodeSectionFrame_encodeSection secIdCode payCode [] (by omega)]
        simp only [Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hdecCode : decodeExact (decodeVec decodeCodeBody) payCode = some [cb] := by
          unfold decodeExact
          have h := decodeVec_encodeVec encodeCodeBody decodeCodeBody
            (fun c => c.locals.length < 4294967296 ∧
                      (∀ g ∈ c.locals, g.1 < 4294967296) ∧
                      instrsU32Ok c.body ∧
                      (encodeVec encodeLocalGroup c.locals ++ encodeInstrs c.body ++ [opEnd]).length < 4294967296)
            (fun c r hc => decodeCodeBody_encodeCodeBody c r hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
            [cb] (by simp)
            (by
              intro c hc; simp at hc; subst hc
              refine ⟨?_, ?_, hinstrsOk, by dsimp [cb]; omega⟩
              · by_cases hlc0 : f.localCount == 0 <;> simp [cb, localGroups, hlc0]
              · intro g hg
                by_cases hlc0 : f.localCount == 0
                · simp [cb, localGroups, hlc0] at hg
                · simp [cb, localGroups, hlc0] at hg; subst hg; unfold maxExtraLocals at hloc; omega)
            []
          simp only [List.append_nil] at h
          simp [payCode, h]
        rw [hdecCode]
        simp [ft, ex, cb, localGroups]
      · change (wasmMagicVersion ++
            encodeSection secIdType payType ++
            encodeSection secIdFunction payFunc ++
            encodeSection secIdExport payExp ++
            encodeSection secIdCode payCode).length < 8192
        unfold encodeSection
        have h1 := encodeU32_length_bounds (UInt32.ofNat payType.length)
        have h2 := encodeU32_length_bounds (UInt32.ofNat payFunc.length)
        have h3 := encodeU32_length_bounds (UInt32.ofNat payExp.length)
        have h4 := encodeU32_length_bounds (UInt32.ofNat payCode.length)
        simp only [List.length_append, List.length_cons, List.length_nil, wasmMagicVersion]
        omega

end Magnetite.Proofs.BinaryRoundTrip
