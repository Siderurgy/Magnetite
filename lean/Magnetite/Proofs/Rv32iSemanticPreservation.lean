import Magnetite.Rv32i.CompilerSpec
import Magnetite.Rv32i.Semantics
import Magnetite.Proofs.Rv32iEncodeRoundTrip

/-!
# RV32I Semantic Preservation, Stack Isolation, and DAL-A Branch Traceability

Proves for the pure functional RV32I compiler `compileToRv32i`:
1. Exact supported-domain characterization:
   `(compileToRv32i m).isSome ↔ SupportedRv32iModule m`.
2. Instruction count bounds, well-formedness, and exact binary round-trip:
   `decodeProgram compiled.codeBytes = some compiled.instrs`.
3. DAL-A branch-traceability soundness and completeness:
   every `Expr.ifElse` node corresponds 1-to-1 to an entry in `compiled.branchTable`
   whose `beqPcOffset` decodes to the exact `beq` word and whose `elsePcOffset - 4`
   decodes to the exact `jal` word in `compiled.codeBytes`.
4. Full end-to-end semantic preservation directly on the emitted raw `.text` bytes:
   termination within `compiled.instrs.length` steps, reaching `pc = ra`,
   returning `a0 = MiniIR.evalModule m args`, restoring `sp`, `ra`, and all
   callee-saved registers `s0..s11`, touching ONLY `[initSp - frameBytes, initSp)`,
   and never trapping.
-/

namespace Magnetite.Proofs.Rv32iSemanticPreservation

open Magnetite.MiniIR
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.Semantics
open Magnetite.Rv32i.Compiler
open Magnetite.Proofs.Rv32iEncodeRoundTrip

/-! ### Part 1: Supported Domain, Length Bounds, and Well-Formedness -/

theorem supportedRv32i_implies_supportedMiniIR (m : MiniIR.Module)
    (h : SupportedRv32iModule m) : SupportedModule m := by
  rcases h with ⟨hver, hfeat, f, hf, hname, hp, hl, hres, hwf, hnodes, hstack, hctrl⟩
  exact ⟨hver, hfeat, f, hf, hname, hp, hl, hres, hwf,
         Nat.le_trans hnodes (by decide : rv32iMaxExprNodes ≤ maxExprNodes), hstack, hctrl⟩

theorem compileBinOpT0A0_some_of_supported (op : BinOp) (h : SupportedBinOp op) :
    ∃ ins, compileBinOpT0A0 op = some ins := by
  cases op <;> simp [SupportedBinOp, isSupportedBinOp, compileBinOpT0A0] at h ⊢

theorem compileExpr_some_of_wf (totalLocals d : Nat) (e : Expr)
    (hwf : ExprWellFormed totalLocals e) :
    ∃ ins, compileExpr totalLocals d e = some ins := by
  induction e generalizing d with
  | const v => exact ⟨compileConstA0 v, rfl⟩
  | localGet idx => exact ⟨[.lw regA0 regSp (UInt32.ofNat (idx * 4))], rfl⟩
  | localLet idx val body ihv ihb =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨_, hv⟩, hb⟩
      rcases ihv d hv with ⟨vi, hvi⟩
      rcases ihb d hb with ⟨bi, hbi⟩
      simp only [compileExpr, hvi, hbi]; exact ⟨_, rfl⟩
  | binary op l r ihl ihr =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hop, hl⟩, hr⟩
      rcases ihl d hl with ⟨li, hli⟩
      rcases ihr (d + 1) hr with ⟨ri, hri⟩
      rcases compileBinOpT0A0_some_of_supported op hop with ⟨oi, hoi⟩
      simp only [compileExpr, hli, hri, hoi]; exact ⟨_, rfl⟩
  | ifElse c t e ihc iht ihe =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hc, ht⟩, he⟩
      rcases ihc d hc with ⟨ci, hci⟩
      rcases iht d ht with ⟨ti, hti⟩
      rcases ihe d he with ⟨ei, hei⟩
      simp only [compileExpr, hci, hti, hei]; exact ⟨_, rfl⟩
  | unsupported _ =>
      simp [ExprWellFormed, exprWellFormedB] at hwf

theorem compileToRv32i_isSome_iff (m : MiniIR.Module) :
    (compileToRv32i m).isSome ↔ SupportedRv32iModule m := by
  constructor
  · intro h
    unfold compileToRv32i at h
    split at h
    · simp at h
    · rename_i hvhf
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hvhf
      cases hf : m.functions with
      | nil => simp [hf] at h
      | cons f rest =>
          cases rest with
          | cons _ _ => simp [hf] at h
          | nil =>
              simp only [hf] at h
              split at h; · simp at h
              split at h; · simp at h
              split at h; · simp at h
              split at h; · simp at h
              split at h; · simp at h
              split at h; · simp at h
              split at h; · simp at h
              split at h; · simp at h
              refine ⟨hvhf.1, hvhf.2, f, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rename_i hname _ _ _ _ _ _ _; simpa [ValidExportName] using hname
              · rename_i _ hp _ _ _ _ _ _; omega
              · rename_i _ _ hl _ _ _ _ _; omega
              · rename_i _ _ _ hres _ _ _ _; simp at hres; exact hres
              · rename_i _ _ _ _ hwf _ _ _; simpa [ExprWellFormed] using hwf
              · rename_i _ _ _ _ _ hnodes _ _; omega
              · rename_i _ _ _ _ _ _ hstack _; omega
              · rename_i _ _ _ _ _ _ _ hctrl; omega
  · intro hsupp
    rcases hsupp with ⟨hver, hfeat, f, hf, hname, hp, hl, hres, hwf, hnodes, hstack, hctrl⟩
    rcases compileExpr_some_of_wf (f.paramCount + f.localCount) 0 f.body hwf with ⟨bi, hbi⟩
    unfold compileToRv32i
    simp [ValidExportName, ExprWellFormed] at hname hwf
    simp [hver, hfeat, hf, hname, hres, hwf, hbi,
          show ¬(f.paramCount > maxParams) by omega,
          show ¬(f.localCount > maxExtraLocals) by omega,
          show ¬(nodeCount f.body > rv32iMaxExprNodes) by omega,
          show ¬(stackDepth f.body > maxStackDepth) by omega,
          show ¬(controlDepth f.body > maxControlDepth) by omega]

theorem compileToRv32i_eq_some {m : MiniIR.Module} {compiled : CompiledRv32iSpec}
    (h : compileToRv32i m = some compiled) :
    ∃ f bi,
      m.version = miniIRVersion ∧
      m.featureFlags = 0 ∧
      m.functions = [f] ∧
      SupportedRv32iFunction f ∧
      compileExpr (f.paramCount + f.localCount) 0 f.body = some bi ∧
      compiled =
        let totalLocals := f.paramCount + f.localCount
        let fb := computeFrameBytes totalLocals (stackDepth f.body)
        let pro := compilePrologue f.paramCount f.localCount fb
        let epi := compileEpilogue fb
        { instrs := pro ++ bi ++ epi
          codeBytes := encodeProgram (pro ++ bi ++ epi)
          frameBytes := fb
          branchTable := collectBranchTrace f.body (pro.length * 4) 0 } := by
  unfold compileToRv32i at h
  split at h
  · simp at h
  · rename_i hvhf
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hvhf
    cases hf : m.functions with
    | nil => simp [hf] at h
    | cons f rest =>
        cases rest with
        | cons _ _ => simp [hf] at h
        | nil =>
            simp only [hf] at h
            split at h; · simp at h
            split at h; · simp at h
            split at h; · simp at h
            split at h; · simp at h
            split at h; · simp at h
            split at h; · simp at h
            split at h; · simp at h
            split at h; · simp at h
            cases hce : compileExpr (f.paramCount + f.localCount) 0 f.body with
            | none => simp [hce] at h
            | some bi =>
                simp only [hce, Option.some.injEq] at h
                rename_i hname hp hl hres hwf hnodes hstack hctrl
                refine ⟨f, bi, hvhf.1, hvhf.2, rfl, ?_, hce, h.symm⟩
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simpa [ValidExportName] using hname
                · omega
                · omega
                · simp at hres; exact hres
                · simpa [ExprWellFormed] using hwf
                · omega
                · omega
                · omega

theorem compileConstA0_length (v : UInt32) :
    (compileConstA0 v).length = constInstrCount v := by
  unfold compileConstA0 constInstrCount
  split
  · rfl
  · split <;> rfl

theorem constInstrCount_le_two (v : UInt32) :
    constInstrCount v ≤ 2 := by
  unfold constInstrCount
  split
  · omega
  · split <;> omega

theorem compileBinOpT0A0_length (op : BinOp) (ins : List Instr)
    (h : compileBinOpT0A0 op = some ins) :
    ins.length = binopInstrCount op := by
  cases op <;> simp [compileBinOpT0A0] at h <;> subst h <;> rfl

theorem binopInstrCount_le_two (op : BinOp) :
    binopInstrCount op ≤ 2 := by
  cases op <;> decide

theorem compileExpr_length (totalLocals d : Nat) (e : Expr) (ins : List Instr)
    (h : compileExpr totalLocals d e = some ins) :
    ins.length = exprInstrCount e := by
  induction e generalizing d ins with
  | const v =>
      simp [compileExpr] at h; subst h; exact compileConstA0_length v
  | localGet idx =>
      simp [compileExpr] at h; subst h; rfl
  | localLet idx val body ihv ihb =>
      simp only [compileExpr, Option.bind_eq_bind] at h
      cases hv : compileExpr totalLocals d val with
      | none => simp [hv] at h
      | some vi =>
          simp only [hv, Option.bind_some] at h
          cases hb : compileExpr totalLocals d body with
          | none => simp [hb] at h
          | some bi =>
              simp only [hb, Option.bind_some, Option.some.injEq] at h
              subst h
              have h1 := ihv d vi hv
              have h2 := ihb d bi hb
              simp only [exprInstrCount, List.length_append, List.length_cons, List.length_nil]
              omega
  | binary op l r ihl ihr =>
      simp only [compileExpr, Option.bind_eq_bind] at h
      cases hl : compileExpr totalLocals d l with
      | none => simp [hl] at h
      | some li =>
          simp only [hl, Option.bind_some] at h
          cases hr : compileExpr totalLocals (d + 1) r with
          | none => simp [hr] at h
          | some ri =>
              simp only [hr, Option.bind_some] at h
              cases ho : compileBinOpT0A0 op with
              | none => simp [ho] at h
              | some oi =>
                  simp only [ho, Option.bind_some, Option.some.injEq] at h
                  subst h
                  have h1 := ihl d li hl
                  have h2 := ihr (d + 1) ri hr
                  have h3 := compileBinOpT0A0_length op oi ho
                  simp only [exprInstrCount, List.length_append, List.length_cons, List.length_nil]
                  omega
  | ifElse c t e ihc iht ihe =>
      simp only [compileExpr, Option.bind_eq_bind] at h
      cases hc : compileExpr totalLocals d c with
      | none => simp [hc] at h
      | some ci =>
          simp only [hc, Option.bind_some] at h
          cases ht : compileExpr totalLocals d t with
          | none => simp [ht] at h
          | some ti =>
              simp only [ht, Option.bind_some] at h
              cases he : compileExpr totalLocals d e with
              | none => simp [he] at h
              | some ei =>
                  simp only [he, Option.bind_some, Option.some.injEq] at h
                  subst h
                  have h1 := ihc d ci hc
                  have h2 := iht d ti ht
                  have h3 := ihe d ei he
                  simp only [exprInstrCount, List.length_append, List.length_cons, List.length_nil]
                  omega
  | unsupported _ => simp [compileExpr] at h

theorem exprInstrCount_bound (e : Expr) :
    exprInstrCount e + 1 ≤ 3 * nodeCount e := by
  induction e with
  | const v =>
      have := constInstrCount_le_two v
      simp [exprInstrCount, nodeCount]; omega
  | localGet _ =>
      simp [exprInstrCount, nodeCount]
  | localLet _ v b ihv ihb =>
      simp only [exprInstrCount, nodeCount]; omega
  | binary op l r ihl ihr =>
      have := binopInstrCount_le_two op
      simp only [exprInstrCount, nodeCount]; omega
  | ifElse c t e ihc iht ihe =>
      simp only [exprInstrCount, nodeCount]; omega
  | unsupported _ =>
      simp [exprInstrCount, nodeCount]

theorem compileParamStores_length (p : Nat) (hp : p ≤ 4) :
    (compileParamStores p).length = p := by
  unfold compileParamStores
  match p, hp with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

theorem compileExtraLocalZerosAux_length (p j k : Nat) :
    (compileExtraLocalZerosAux p j k).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [compileExtraLocalZerosAux, ih]

theorem compilePrologue_length (p l fb : Nat) (hp : p ≤ 4) :
    (compilePrologue p l fb).length = 1 + p + l := by
  simp only [compilePrologue, compileExtraLocalZeros, List.length_append, List.length_cons,
             List.length_nil, compileParamStores_length p hp, compileExtraLocalZerosAux_length]

theorem compileEpilogue_length (fb : Nat) :
    (compileEpilogue fb).length = 2 := rfl

theorem computeFrameBytes_props (totalLocals maxStack : Nat)
    (ht : totalLocals ≤ 20) (hs : maxStack ≤ 64) :
    let fb := computeFrameBytes totalLocals maxStack
    fb % 16 = 0 ∧ (totalLocals + maxStack) * 4 ≤ fb ∧ fb ≤ 336 := by
  unfold computeFrameBytes
  dsimp only
  omega

private theorem uint32_and_0xfff_lt (v : UInt32) : (v &&& 0xFFF).toNat < 4096 := by
  have h : (v &&& 0xFFF).toNat = v.toNat % 4096 := by
    change v.toNat &&& 4095 = v.toNat % 4096
    exact Nat.and_two_pow_sub_one_eq_mod v.toNat 12
  omega

private theorem uint32_and_hi20_mod (v : UInt32) : (v &&& (0xFFFFF000 : UInt32)).toNat % 4096 = 0 := by
  have h : (v &&& (0xFFFFF000 : UInt32)).toNat = (v.toNat / 4096) * 4096 := by
    have hlt : v.toNat < 4294967296 := v.toBitVec.isLt
    have hq : (v.toNat / 4096) * 4096 < 4294967296 := by omega
    have heq : v &&& (0xFFFFF000 : UInt32) = UInt32.ofNat ((v.toNat / 4096) * 4096) := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq
      intro i
      change (v.toNat &&& (0xFFFFF000 : UInt32).toNat).testBit i = (((v.toNat / 4096) * 4096) % 4294967296).testBit i
      rw [Nat.mod_eq_of_lt hq, Nat.testBit_and]
      have hmul : (v.toNat / 4096) * 4096 = (v.toNat / 2 ^ 12) <<< 12 := by rw [Nat.shiftLeft_eq]
      rw [hmul, Nat.testBit_shiftLeft]
      have hm : (0xFFFFF000 : UInt32).toNat = (2 ^ 20 - 1) <<< 12 := rfl
      rw [hm, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < 32
      · by_cases h12 : 12 ≤ i
        · rw [Nat.testBit_div_two_pow, show i - 12 + 12 = i by omega]
          simp [h12, show i - 12 < 20 by omega]
        · simp [h12]
      · have hv0 : v.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
        rw [Nat.testBit_div_two_pow]
        have hv1 : v.toNat.testBit (i - 12 + 12) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i - 12 + 12)))
        simp [hv0, hv1]
    rw [heq]; change ((v.toNat / 4096) * 4096) % 4294967296 = _; exact Nat.mod_eq_of_lt hq
  omega

private theorem uint32_toNat_ofNat_small {n : Nat} (h : n < 4294967296) :
    (UInt32.ofNat n).toNat = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt h

theorem compileConstA0_wf (v : UInt32) :
    ∀ i ∈ compileConstA0 v, i.wf := by
  unfold compileConstA0
  split
  · intro i hi; simp at hi; subst hi
    exact ⟨by decide, by decide, uint32_and_0xfff_lt v⟩
  · split
    · rename_i hlo
      intro i hi; simp at hi; subst hi
      refine ⟨by decide, ?_⟩
      have hmask : (v &&& 0xFFF).toNat = v.toNat % 4096 := by
        change v.toNat &&& 4095 = _; exact Nat.and_two_pow_sub_one_eq_mod v.toNat 12
      simp only [beq_iff_eq] at hlo
      have h0 : (v &&& 0xFFF).toNat = 0 := by rw [hlo]; rfl
      omega
    · intro i hi; simp at hi
      rcases hi with rfl | rfl
      · exact ⟨by decide, uint32_and_hi20_mod (v + 0x800)⟩
      · exact ⟨by decide, by decide, uint32_and_0xfff_lt v⟩

theorem compileBinOpT0A0_wf (op : BinOp) (ins : List Instr)
    (h : compileBinOpT0A0 op = some ins) :
    ∀ i ∈ ins, i.wf := by
  cases op <;> simp only [compileBinOpT0A0, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    intro i hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;>
    rcases hi with rfl | rfl <;> simp [Instr.wf, regA0, regT0, regZero]

theorem compileExpr_wf (totalLocals d : Nat) (e : Expr) (ins : List Instr)
    (ht : totalLocals ≤ 20)
    (hs : d + stackDepth e ≤ 64)
    (hn : nodeCount e ≤ rv32iMaxExprNodes)
    (hwf : ExprWellFormed totalLocals e)
    (h : compileExpr totalLocals d e = some ins) :
    ∀ i ∈ ins, i.wf := by
  induction e generalizing d ins with
  | const v =>
      simp only [compileExpr, Option.some.injEq] at h; subst h; exact compileConstA0_wf v
  | localGet idx =>
      simp only [ExprWellFormed, exprWellFormedB, decide_eq_true_eq] at hwf
      simp only [compileExpr, Option.some.injEq] at h; subst h
      intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; subst hi
      refine ⟨by decide, by decide, ?_⟩
      rw [uint32_toNat_ofNat_small (by omega)]; omega
  | localLet idx val body ihv ihb =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases hwf with ⟨⟨hidx, hv⟩, hb⟩
      simp only [stackDepth, nodeCount] at hs hn
      simp only [compileExpr, Option.bind_eq_bind] at h
      cases h1 : compileExpr totalLocals d val with
      | none => simp [h1] at h
      | some vi =>
          simp only [h1, Option.bind_some] at h
          cases h2 : compileExpr totalLocals d body with
          | none => simp [h2] at h
          | some bi =>
              simp only [h2, Option.bind_some, Option.some.injEq] at h
              subst h
              have w1 := ihv d vi (by omega) (by omega) hv h1
              have w2 := ihb d bi (by omega) (by omega) hb h2
              intro i hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with (h | rfl) | h
              · exact w1 i h
              · refine ⟨by decide, by decide, ?_⟩
                rw [uint32_toNat_ofNat_small (by omega)]; omega
              · exact w2 i h
  | binary op l r ihl ihr =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨_, hl⟩, hr⟩
      simp only [stackDepth, nodeCount] at hs hn
      simp only [compileExpr, Option.bind_eq_bind] at h
      cases h1 : compileExpr totalLocals d l with
      | none => simp [h1] at h
      | some li =>
          simp only [h1, Option.bind_some] at h
          cases h2 : compileExpr totalLocals (d + 1) r with
          | none => simp [h2] at h
          | some ri =>
              simp only [h2, Option.bind_some] at h
              cases h3 : compileBinOpT0A0 op with
              | none => simp [h3] at h
              | some oi =>
                  simp only [h3, Option.bind_some, Option.some.injEq] at h
                  subst h
                  have w1 := ihl d li (by omega) (by omega) hl h1
                  have w2 := ihr (d + 1) ri (by omega) (by omega) hr h2
                  have w3 := compileBinOpT0A0_wf op oi h3
                  intro i hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with (((h | rfl) | h) | rfl) | h
                  · exact w1 i h
                  · refine ⟨by decide, by decide, ?_⟩
                    rw [uint32_toNat_ofNat_small (by omega)]; omega
                  · exact w2 i h
                  · refine ⟨by decide, by decide, ?_⟩
                    rw [uint32_toNat_ofNat_small (by omega)]; omega
                  · exact w3 i h
  | ifElse c t e ihc iht ihe =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hc, ht'⟩, he'⟩
      simp only [stackDepth, nodeCount, rv32iMaxExprNodes] at hs hn
      simp only [compileExpr, Option.bind_eq_bind] at h
      cases h1 : compileExpr totalLocals d c with
      | none => simp [h1] at h
      | some ci =>
          simp only [h1, Option.bind_some] at h
          cases h2 : compileExpr totalLocals d t with
          | none => simp [h2] at h
          | some ti =>
              simp only [h2, Option.bind_some] at h
              cases h3 : compileExpr totalLocals d e with
              | none => simp [h3] at h
              | some ei =>
                  simp only [h3, Option.bind_some, Option.some.injEq] at h
                  subst h
                  have w1 := ihc d ci (by omega) (by simp only [rv32iMaxExprNodes]; omega) hc h1
                  have w2 := iht d ti (by omega) (by simp only [rv32iMaxExprNodes]; omega) ht' h2
                  have w3 := ihe d ei (by omega) (by simp only [rv32iMaxExprNodes]; omega) he' h3
                  have hbt := exprInstrCount_bound t
                  have hbe := exprInstrCount_bound e
                  intro i hi; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with (((h | rfl) | h) | rfl) | h
                  · exact w1 i h
                  · refine ⟨by decide, by decide, ?_, ?_⟩
                    · rw [uint32_toNat_ofNat_small (by omega)]; omega
                    · rw [uint32_toNat_ofNat_small (by omega)]; omega
                  · exact w2 i h
                  · refine ⟨by decide, ?_, ?_⟩
                    · rw [uint32_toNat_ofNat_small (by omega)]; omega
                    · rw [uint32_toNat_ofNat_small (by omega)]; omega
                  · exact w3 i h
  | unsupported _ => simp [compileExpr] at h

theorem compilePrologue_wf (p l fb : Nat) (hp : p ≤ 4) (hl : l ≤ 16) :
    ∀ i ∈ compilePrologue p l fb, i.wf := by
  intro i hi
  simp only [compilePrologue, compileExtraLocalZeros, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (rfl | hps) | hzl
  · exact ⟨by decide, by decide, uint32_and_0xfff_lt _⟩
  · unfold compileParamStores at hps
    simp only [List.mem_append] at hps
    rcases hps with ((h1 | h2) | h3) | h4
    · split at h1 <;> simp at h1; subst h1; simp [Instr.wf, regSp, regA0]
    · split at h2 <;> simp at h2; subst h2; simp [Instr.wf, regSp, regA1]
    · split at h3 <;> simp at h3; subst h3; simp [Instr.wf, regSp, regA2]
    · split at h4 <;> simp at h4; subst h4; simp [Instr.wf, regSp, regA3]
  · have haux : ∀ j k, j + k ≤ 16 → ∀ x ∈ compileExtraLocalZerosAux p j k, x.wf := by
      intro j k hjk
      induction k generalizing j with
      | zero => intro x hx; simp [compileExtraLocalZerosAux] at hx
      | succ k ih =>
          intro x hx
          simp only [compileExtraLocalZerosAux, List.mem_cons] at hx
          rcases hx with rfl | hrest
          · refine ⟨by decide, by decide, ?_⟩
            rw [uint32_toNat_ofNat_small (by omega)]; omega
          · exact ih (j + 1) (by omega) x hrest
    exact haux 0 l (by omega) i hzl

theorem compileEpilogue_wf (fb : Nat) (hfb : fb ≤ 336) :
    ∀ i ∈ compileEpilogue fb, i.wf := by
  intro i hi
  simp only [compileEpilogue, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · refine ⟨by decide, by decide, ?_⟩
    rw [uint32_toNat_ofNat_small (by omega)]; omega
  · simp [Instr.wf, regZero, regRa]

/-- Every instruction emitted by `compileToRv32i` is well-formed and decodes back cleanly. -/
theorem compileToRv32i_instrs_wf (m : MiniIR.Module) (compiled : CompiledRv32iSpec)
    (h : compileToRv32i m = some compiled) :
    (∀ i ∈ compiled.instrs, i.wf) ∧
    decodeProgram compiled.codeBytes = some compiled.instrs := by
  rcases compileToRv32i_eq_some h with ⟨f, bi, _, _, _, hsf, hce, rfl⟩
  rcases hsf with ⟨_, hp, hl, _, hwf, hnodes, hstack, _⟩
  simp only [maxParams, maxExtraLocals, maxStackDepth] at hp hl hstack
  have hfb := computeFrameBytes_props (f.paramCount + f.localCount) (stackDepth f.body) (by omega) (by omega)
  have hwfAll : ∀ i ∈ compilePrologue f.paramCount f.localCount
      (computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body)) ++
      bi ++ compileEpilogue (computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body)), i.wf := by
    intro i hi
    simp only [List.mem_append] at hi
    rcases hi with (h1 | h2) | h3
    · exact compilePrologue_wf f.paramCount f.localCount _ (by omega) (by omega) i h1
    · exact compileExpr_wf (f.paramCount + f.localCount) 0 f.body bi (by omega) (by omega) hnodes hwf hce i h2
    · exact compileEpilogue_wf _ hfb.2.2 i h3
  exact ⟨hwfAll, decodeProgram_encodeProgram _ hwfAll⟩

/-! ### Part 2: DAL-A Branch Traceability Completeness & Soundness -/

theorem collectBranchTrace_length (e : Expr) (basePcOff baseIfIdx : Nat) :
    (collectBranchTrace e basePcOff baseIfIdx).length = ifCount e := by
  induction e generalizing basePcOff baseIfIdx with
  | const _ | localGet _ | unsupported _ => rfl
  | localLet _ val body ihv ihb =>
      simp only [collectBranchTrace, ifCount, List.length_append, ihv, ihb]
  | binary _ l r ihl ihr =>
      simp only [collectBranchTrace, ifCount, List.length_append, ihl, ihr]
  | ifElse c t e ihc iht ihe =>
      simp only [collectBranchTrace, ifCount, List.length_append, List.length_cons, List.length_nil,
                 ihc, iht, ihe]

theorem collectBranchTrace_ifIndex (e : Expr) (basePcOff baseIfIdx k : Nat)
    (hk : k < (collectBranchTrace e basePcOff baseIfIdx).length) :
    (collectBranchTrace e basePcOff baseIfIdx)[k].ifIndex = baseIfIdx + k := by
  induction e generalizing basePcOff baseIfIdx k with
  | const _ | localGet _ | unsupported _ => simp [collectBranchTrace] at hk
  | localLet _ val body ihv ihb =>
      simp only [collectBranchTrace] at hk ⊢
      by_cases hlt : k < (collectBranchTrace val basePcOff baseIfIdx).length
      · rw [List.getElem_append_left hlt]; exact ihv basePcOff baseIfIdx k hlt
      · have hlen := collectBranchTrace_length val basePcOff baseIfIdx
        rw [List.getElem_append_right (by omega)]
        rw [ihb _ _ (k - (collectBranchTrace val basePcOff baseIfIdx).length) (by simp at hk; omega)]
        omega
  | binary _ l r ihl ihr =>
      simp only [collectBranchTrace] at hk ⊢
      by_cases hlt : k < (collectBranchTrace l basePcOff baseIfIdx).length
      · rw [List.getElem_append_left hlt]; exact ihl basePcOff baseIfIdx k hlt
      · have hlen := collectBranchTrace_length l basePcOff baseIfIdx
        rw [List.getElem_append_right (by omega)]
        rw [ihr _ _ (k - (collectBranchTrace l basePcOff baseIfIdx).length) (by simp at hk; omega)]
        omega
  | ifElse c t e ihc iht ihe =>
      simp only [collectBranchTrace] at hk ⊢
      have hlc := collectBranchTrace_length c basePcOff baseIfIdx
      have hlt := collectBranchTrace_length t (basePcOff + exprInstrCount c * 4 + 4) (baseIfIdx + ifCount c + 1)
      let ct := collectBranchTrace c basePcOff baseIfIdx
      let entry : BranchTraceEntry :=
        { ifIndex := baseIfIdx + ifCount c
          beqPcOffset := basePcOff + exprInstrCount c * 4
          elsePcOffset := basePcOff + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4
          joinPcOffset := basePcOff + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4 + exprInstrCount e * 4 }
      let tt := collectBranchTrace t (basePcOff + exprInstrCount c * 4 + 4) (baseIfIdx + ifCount c + 1)
      let et := collectBranchTrace e (basePcOff + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4)
                  (baseIfIdx + ifCount c + 1 + ifCount t)
      have hct : ct.length = ifCount c := hlc
      have htt : tt.length = ifCount t := hlt
      have hlenAll : (ct ++ [entry] ++ tt ++ et).length = ct.length + 1 + tt.length + et.length := by
        simp; omega
      change k < (ct ++ [entry] ++ tt ++ et).length at hk
      change (ct ++ [entry] ++ tt ++ et)[k].ifIndex = baseIfIdx + k
      by_cases hk1 : k < ct.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left hk1]
        exact ihc basePcOff baseIfIdx k hk1
      · by_cases hk2 : k = ct.length
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by omega)]
          simp [hk2, entry, hct]
        · by_cases hk3 : k < ct.length + 1 + tt.length
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
            have hidxT : k - (ct ++ [entry]).length = k - (ct.length + 1) := by simp
            have hltT : k - (ct.length + 1) < tt.length := by omega
            have hres := iht _ _ (k - (ct.length + 1)) hltT
            change tt[k - (ct.length + 1)].ifIndex = baseIfIdx + ifCount c + 1 + (k - (ct.length + 1)) at hres
            have h1 : tt[k - (ct ++ [entry]).length]'(by simp; omega) = tt[k - (ct.length + 1)]'hltT := by
              congr 1
            rw [h1, hres]; omega
          · rw [List.getElem_append_right (by simp; omega)]
            have hidxE : k - (ct ++ [entry] ++ tt).length = k - (ct.length + 1 + tt.length) := by
              simp; omega
            have hltE : k - (ct.length + 1 + tt.length) < et.length := by omega
            have hres := ihe _ _ (k - (ct.length + 1 + tt.length)) hltE
            change et[k - (ct.length + 1 + tt.length)].ifIndex =
                   baseIfIdx + ifCount c + 1 + ifCount t + (k - (ct.length + 1 + tt.length)) at hres
            have h1 : et[k - (ct ++ [entry] ++ tt).length]'(by simp; omega) = et[k - (ct.length + 1 + tt.length)]'hltE := by
              congr 1
            rw [h1, hres]; omega

private def SliceAt (prog ins : List Instr) (startIdx : Nat) : Prop :=
  startIdx + ins.length ≤ prog.length ∧
  ∀ k (hk : k < ins.length), prog[startIdx + k]? = some ins[k]

private theorem sliceAt_congr {prog ins : List Instr} {s1 s2 : Nat}
    (h : SliceAt prog ins s1) (heq : s1 = s2) : SliceAt prog ins s2 := heq ▸ h

private theorem sliceAt_left {prog a b : List Instr} {s : Nat}
    (h : SliceAt prog (a ++ b) s) : SliceAt prog a s := by
  rcases h with ⟨hlen, hget⟩
  simp only [List.length_append] at hlen
  refine ⟨by omega, fun k hk => ?_⟩
  have h1 := hget k (by simp; omega)
  rwa [List.getElem_append_left hk] at h1

private theorem sliceAt_right {prog a b : List Instr} {s : Nat}
    (h : SliceAt prog (a ++ b) s) : SliceAt prog b (s + a.length) := by
  rcases h with ⟨hlen, hget⟩
  simp only [List.length_append] at hlen
  refine ⟨by omega, fun k hk => ?_⟩
  have h1 := hget (a.length + k) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at h1
  have hsub : a.length + k - a.length = k := by omega
  have hadd : s + (a.length + k) = s + a.length + k := by omega
  simpa [hsub, hadd] using h1

private theorem sliceAt_singleton {prog : List Instr} {x : Instr} {s : Nat}
    (h : SliceAt prog [x] s) : s < prog.length ∧ prog[s]? = some x := by
  rcases h with ⟨hlen, hget⟩
  simp only [List.length_cons, List.length_nil] at hlen
  have h0 := hget 0 (by simp)
  simpa using And.intro (show s < prog.length by omega) h0

private theorem fetchDecode_at_idx (prog : List Instr) (hwf : ∀ i ∈ prog, i.wf)
    (idx : Nat) (x : Instr) (hidx : idx < prog.length) (hget : prog[idx]? = some x) :
    (fetchWordAt (encodeProgram prog) (idx * 4) >>= decodeInstr) = some x := by
  rw [fetchWordAt_encodeProgram prog idx hidx]
  have heq : prog[idx] = x := by
    have := List.getElem?_eq_getElem hidx
    rw [this] at hget; exact Option.some.inj hget
  rw [heq]
  have hxwf : x.wf := by
    rw [← heq]; exact hwf _ (List.getElem_mem hidx)
  exact decodeInstr_encodeInstr x hxwf

private theorem collectBranchTrace_sound_aux
    (prog : List Instr) (hwfProg : ∀ i ∈ prog, i.wf)
    (totalLocals d startIdx baseIfIdx : Nat) (e : Expr) (ins : List Instr)
    (hcomp : compileExpr totalLocals d e = some ins)
    (hslice : SliceAt prog ins startIdx) :
    ∀ entry ∈ collectBranchTrace e (startIdx * 4) baseIfIdx,
      entry.beqPcOffset % 4 = 0 ∧
      entry.elsePcOffset % 4 = 0 ∧
      entry.joinPcOffset % 4 = 0 ∧
      startIdx * 4 ≤ entry.beqPcOffset ∧
      entry.beqPcOffset + 8 ≤ entry.elsePcOffset ∧
      entry.elsePcOffset ≤ entry.joinPcOffset ∧
      entry.joinPcOffset ≤ (startIdx + exprInstrCount e) * 4 ∧
      (fetchWordAt (encodeProgram prog) entry.beqPcOffset >>= decodeInstr) =
        some (.beq regA0 regZero (UInt32.ofNat (entry.elsePcOffset - entry.beqPcOffset))) ∧
      (fetchWordAt (encodeProgram prog) (entry.elsePcOffset - 4) >>= decodeInstr) =
        some (.jal regZero (UInt32.ofNat (entry.joinPcOffset - (entry.elsePcOffset - 4)))) := by
  induction e generalizing d startIdx baseIfIdx ins with
  | const _ | localGet _ | unsupported _ =>
      intro entry hentry; simp [collectBranchTrace] at hentry
  | localLet idx val body ihv ihb =>
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases h1 : compileExpr totalLocals d val with
      | none => simp [h1] at hcomp
      | some vi =>
          simp only [h1, Option.bind_some] at hcomp
          cases h2 : compileExpr totalLocals d body with
          | none => simp [h2] at hcomp
          | some bi =>
              simp only [h2, Option.bind_some, Option.some.injEq] at hcomp
              subst hcomp
              have hlenV := compileExpr_length totalLocals d val vi h1
              have hsV := sliceAt_left (sliceAt_left hslice)
              have hsB : SliceAt prog bi (startIdx + (exprInstrCount val + 1)) := by
                have hr := sliceAt_right hslice
                simp only [List.length_append, List.length_cons, List.length_nil, hlenV] at hr
                exact hr
              intro entry hentry
              simp only [collectBranchTrace, List.mem_append] at hentry
              rcases hentry with hv | hb
              · rcases ihv d startIdx baseIfIdx vi h1 hsV entry hv with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                exact ⟨a1, a2, a3, a4, a5, a6, by simp only [exprInstrCount]; omega, a8, a9⟩
              · have hpcEq : startIdx * 4 + (exprInstrCount val + 1) * 4 =
                             (startIdx + (exprInstrCount val + 1)) * 4 := by omega
                rw [hpcEq] at hb
                rcases ihb d (startIdx + (exprInstrCount val + 1)) (baseIfIdx + ifCount val) bi h2 hsB entry hb with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                exact ⟨a1, a2, a3, by omega, a5, a6, by simp only [exprInstrCount]; omega, a8, a9⟩
  | binary op l r ihl ihr =>
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases h1 : compileExpr totalLocals d l with
      | none => simp [h1] at hcomp
      | some li =>
          simp only [h1, Option.bind_some] at hcomp
          cases h2 : compileExpr totalLocals (d + 1) r with
          | none => simp [h2] at hcomp
          | some ri =>
              simp only [h2, Option.bind_some] at hcomp
              cases h3 : compileBinOpT0A0 op with
              | none => simp [h3] at hcomp
              | some oi =>
                  simp only [h3, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  have hlenL := compileExpr_length totalLocals d l li h1
                  have hsL := sliceAt_left (sliceAt_left (sliceAt_left (sliceAt_left hslice)))
                  have hsR : SliceAt prog ri (startIdx + (exprInstrCount l + 1)) := by
                    have hr := sliceAt_right (sliceAt_left (sliceAt_left hslice))
                    simp only [List.length_append, List.length_cons, List.length_nil, hlenL] at hr
                    exact hr
                  intro entry hentry
                  simp only [collectBranchTrace, List.mem_append] at hentry
                  rcases hentry with hl | hr
                  · rcases ihl d startIdx baseIfIdx li h1 hsL entry hl with
                      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                    exact ⟨a1, a2, a3, a4, a5, a6, by simp only [exprInstrCount]; omega, a8, a9⟩
                  · have hpcEq : startIdx * 4 + (exprInstrCount l + 1) * 4 =
                                 (startIdx + (exprInstrCount l + 1)) * 4 := by omega
                    rw [hpcEq] at hr
                    rcases ihr (d + 1) (startIdx + (exprInstrCount l + 1)) (baseIfIdx + ifCount l) ri h2 hsR entry hr with
                      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                    exact ⟨a1, a2, a3, by omega, a5, a6, by simp only [exprInstrCount]; omega, a8, a9⟩
  | ifElse c t e ihc iht ihe =>
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases h1 : compileExpr totalLocals d c with
      | none => simp [h1] at hcomp
      | some ci =>
          simp only [h1, Option.bind_some] at hcomp
          cases h2 : compileExpr totalLocals d t with
          | none => simp [h2] at hcomp
          | some ti =>
              simp only [h2, Option.bind_some] at hcomp
              cases h3 : compileExpr totalLocals d e with
              | none => simp [h3] at hcomp
              | some ei =>
                  simp only [h3, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  have hlenC := compileExpr_length totalLocals d c ci h1
                  have hlenT := compileExpr_length totalLocals d t ti h2
                  have hsC := sliceAt_left (sliceAt_left (sliceAt_left (sliceAt_left hslice)))
                  have hsBeq : SliceAt prog [.beq regA0 regZero (UInt32.ofNat ((exprInstrCount t + 2) * 4))]
                      (startIdx + exprInstrCount c) := by
                    have h := sliceAt_right (sliceAt_left (sliceAt_left (sliceAt_left hslice)))
                    rwa [hlenC] at h
                  have hsT : SliceAt prog ti (startIdx + exprInstrCount c + 1) :=
                    sliceAt_congr (sliceAt_right (sliceAt_left (sliceAt_left hslice))) (by simp [hlenC]; omega)
                  have hsJal : SliceAt prog [.jal regZero (UInt32.ofNat ((exprInstrCount e + 1) * 4))]
                      (startIdx + exprInstrCount c + 1 + exprInstrCount t) :=
                    sliceAt_congr (sliceAt_right (sliceAt_left hslice)) (by simp [hlenC, hlenT]; omega)
                  have hsE : SliceAt prog ei (startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) :=
                    sliceAt_congr (sliceAt_right hslice) (by simp [hlenC, hlenT]; omega)
                  intro entry hentry
                  simp only [collectBranchTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hentry
                  rcases hentry with ((hc' | rfl) | ht') | he'
                  · rcases ihc d startIdx baseIfIdx ci h1 hsC entry hc' with
                      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                    exact ⟨a1, a2, a3, a4, a5, a6, by simp only [exprInstrCount]; omega, a8, a9⟩
                  · rcases sliceAt_singleton hsBeq with ⟨hbLt, hbGet⟩
                    rcases sliceAt_singleton hsJal with ⟨hjLt, hjGet⟩
                    dsimp only
                    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
                            by simp only [exprInstrCount]; omega, ?_, ?_⟩
                    · have hmul : startIdx * 4 + exprInstrCount c * 4 = (startIdx + exprInstrCount c) * 4 := by omega
                      have hdiff : startIdx * 4 + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4 -
                                   (startIdx * 4 + exprInstrCount c * 4) = (exprInstrCount t + 2) * 4 := by omega
                      rw [hdiff, hmul]
                      exact fetchDecode_at_idx prog hwfProg _ _ hbLt hbGet
                    · have hmul : startIdx * 4 + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4 - 4 =
                                  (startIdx + exprInstrCount c + 1 + exprInstrCount t) * 4 := by omega
                      have hdiff : startIdx * 4 + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4 +
                                   exprInstrCount e * 4 -
                                   (startIdx * 4 + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4 - 4) =
                                   (exprInstrCount e + 1) * 4 := by omega
                      rw [hdiff, hmul]
                      exact fetchDecode_at_idx prog hwfProg _ _ hjLt hjGet
                  · have hpcT : startIdx * 4 + exprInstrCount c * 4 + 4 =
                                (startIdx + exprInstrCount c + 1) * 4 := by omega
                    rw [hpcT] at ht'
                    rcases iht d (startIdx + exprInstrCount c + 1) (baseIfIdx + ifCount c + 1) ti h2 hsT entry ht' with
                      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                    exact ⟨a1, a2, a3, by omega, a5, a6, by simp only [exprInstrCount]; omega, a8, a9⟩
                  · have hpcE : startIdx * 4 + exprInstrCount c * 4 + (exprInstrCount t + 2) * 4 =
                                (startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) * 4 := by omega
                    rw [hpcE] at he'
                    rcases ihe d (startIdx + exprInstrCount c + 1 + exprInstrCount t + 1)
                        (baseIfIdx + ifCount c + 1 + ifCount t) ei h3 hsE entry he' with
                      ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
                    exact ⟨a1, a2, a3, by omega, a5, a6, by simp only [exprInstrCount]; omega, a8, a9⟩

/--
  DAL-A Branch Traceability Theorem:
  For every compiled module, `compiled.branchTable` is exact (1-to-1 with every `Expr.ifElse`
  node in sequential order `0 .. ifCount f.body - 1`), and at every entry's `beqPcOffset`
  and `elsePcOffset - 4` in the emitted `compiled.codeBytes`, binary decoding yields the exact
  conditional branch (`beq a0, zero, elseRel`) and join jump (`jal zero, joinRel`).
-/
theorem branchTable_sound_and_complete (m : MiniIR.Module) (f : MiniIR.Function)
    (compiled : CompiledRv32iSpec)
    (hf : m.functions = [f])
    (h : compileToRv32i m = some compiled) :
    compiled.branchTable.length = ifCount f.body ∧
    (∀ k (hk : k < compiled.branchTable.length), compiled.branchTable[k].ifIndex = k) ∧
    (∀ entry ∈ compiled.branchTable,
      entry.beqPcOffset % 4 = 0 ∧
      entry.elsePcOffset % 4 = 0 ∧
      entry.joinPcOffset % 4 = 0 ∧
      entry.beqPcOffset + 8 ≤ entry.elsePcOffset ∧
      entry.elsePcOffset ≤ entry.joinPcOffset ∧
      entry.joinPcOffset ≤ compiled.codeBytes.length ∧
      (fetchWordAt compiled.codeBytes entry.beqPcOffset >>= decodeInstr) =
        some (.beq regA0 regZero (UInt32.ofNat (entry.elsePcOffset - entry.beqPcOffset))) ∧
      (fetchWordAt compiled.codeBytes (entry.elsePcOffset - 4) >>= decodeInstr) =
        some (.jal regZero (UInt32.ofNat (entry.joinPcOffset - (entry.elsePcOffset - 4))))) := by
  have hwf := (compileToRv32i_instrs_wf m compiled h).1
  rcases compileToRv32i_eq_some h with ⟨f', bi, _, _, hf', _, hce, rfl⟩
  rw [hf] at hf'; injection hf' with hfeq; subst hfeq
  dsimp only
  let fb := computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body)
  let pro := compilePrologue f.paramCount f.localCount fb
  let epi := compileEpilogue fb
  have hlenB := compileExpr_length (f.paramCount + f.localCount) 0 f.body bi hce
  have hsAll : SliceAt (pro ++ bi ++ epi) (pro ++ bi ++ epi) 0 :=
    ⟨by omega, fun k hk => by simp⟩
  have hsB : SliceAt (pro ++ bi ++ epi) bi pro.length :=
    sliceAt_congr (sliceAt_right (sliceAt_left hsAll)) (by omega)
  refine ⟨collectBranchTrace_length f.body (pro.length * 4) 0,
          fun k hk => by simpa using collectBranchTrace_ifIndex f.body (pro.length * 4) 0 k hk,
          fun entry hentry => ?_⟩
  rcases collectBranchTrace_sound_aux (pro ++ bi ++ epi) hwf (f.paramCount + f.localCount) 0
      pro.length 0 f.body bi hce hsB entry hentry with
    ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  have hcodeLen : (encodeProgram (pro ++ bi ++ epi)).length = (pro ++ bi ++ epi).length * 4 :=
    encodeProgram_length _
  simp only [List.length_append, hlenB] at hcodeLen
  exact ⟨a1, a2, a3, a5, a6, by change entry.joinPcOffset ≤ (encodeProgram (pro ++ bi ++ epi)).length; omega, a8, a9⟩

/-! ### Part 3: Memory Word Semantics, Frame Isolation, and Step Composition -/

private theorem uint32_add_toNat_no_wrap {a b : UInt32} (h : a.toNat + b.toNat < 4294967296) :
    (a + b).toNat = a.toNat + b.toNat := by
  change (a.toNat + b.toNat) % 4294967296 = a.toNat + b.toNat
  exact Nat.mod_eq_of_lt h

private theorem uint32_ne_of_toNat_ne {a b : UInt32} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg UInt32.toNat heq)

private theorem readWordLE_writeWordLE_same (mem : Memory) (addr val : UInt32)
    (halign : addr.toNat % 4 = 0) :
    ∃ mem', writeWordLE mem addr val = some mem' ∧ readWordLE mem' addr = some val := by
  have hlt : addr.toNat < 4294967296 := addr.toBitVec.isLt
  have h1 : (addr + 1).toNat = addr.toNat + 1 := uint32_add_toNat_no_wrap (by change addr.toNat + 1 < 4294967296; omega)
  have h2 : (addr + 2).toNat = addr.toNat + 2 := uint32_add_toNat_no_wrap (by change addr.toNat + 2 < 4294967296; omega)
  have h3 : (addr + 3).toNat = addr.toNat + 3 := uint32_add_toNat_no_wrap (by change addr.toNat + 3 < 4294967296; omega)
  have n10 : (addr + 1 == addr) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have n20 : (addr + 2 == addr) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have n21 : (addr + 2 == addr + 1) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have n30 : (addr + 3 == addr) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have n31 : (addr + 3 == addr + 1) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have n32 : (addr + 3 == addr + 2) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  let mem' : Memory := fun a =>
    if a == addr then (val &&& 0xFF).toUInt8
    else if a == addr + 1 then ((val >>> 8) &&& 0xFF).toUInt8
    else if a == addr + 2 then ((val >>> 16) &&& 0xFF).toUInt8
    else if a == addr + 3 then ((val >>> 24) &&& 0xFF).toUInt8
    else mem a
  refine ⟨mem', by simp only [writeWordLE, halign, beq_self_eq_true, ↓reduceIte]; rfl, ?_⟩
  simp only [readWordLE, mem', halign, beq_self_eq_true, ↓reduceIte, n10, n20, n21, n30, n31, n32, Bool.false_eq_true]
  rw [bytes4ToWordLE_wordToBytesLE]

private theorem writeWordLE_preserves_byte (mem mem' : Memory) (addr val x : UInt32)
    (halign : addr.toNat % 4 = 0)
    (hw : writeWordLE mem addr val = some mem')
    (hdisj : x.toNat < addr.toNat ∨ addr.toNat + 4 ≤ x.toNat) :
    mem' x = mem x := by
  have hlt : addr.toNat < 4294967296 := addr.toBitVec.isLt
  have h1 : (addr + 1).toNat = addr.toNat + 1 := uint32_add_toNat_no_wrap (by change addr.toNat + 1 < 4294967296; omega)
  have h2 : (addr + 2).toNat = addr.toNat + 2 := uint32_add_toNat_no_wrap (by change addr.toNat + 2 < 4294967296; omega)
  have h3 : (addr + 3).toNat = addr.toNat + 3 := uint32_add_toNat_no_wrap (by change addr.toNat + 3 < 4294967296; omega)
  simp only [writeWordLE, halign, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hw
  subst hw
  have e0 : (x == addr) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have e1 : (x == addr + 1) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have e2 : (x == addr + 2) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  have e3 : (x == addr + 3) = false := beq_false_of_ne (uint32_ne_of_toNat_ne (by omega))
  simp [e0, e1, e2, e3]

private theorem readWordLE_writeWordLE_ne (mem mem' : Memory) (a b val : UInt32)
    (ha : a.toNat % 4 = 0) (hb : b.toNat % 4 = 0) (hne : a ≠ b)
    (hw : writeWordLE mem a val = some mem') :
    readWordLE mem' b = readWordLE mem b := by
  have hneNat : a.toNat ≠ b.toNat := fun h => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  have hltb : b.toNat < 4294967296 := b.toBitVec.isLt
  have h1 : (b + 1).toNat = b.toNat + 1 := uint32_add_toNat_no_wrap (by change b.toNat + 1 < 4294967296; omega)
  have h2 : (b + 2).toNat = b.toNat + 2 := uint32_add_toNat_no_wrap (by change b.toNat + 2 < 4294967296; omega)
  have h3 : (b + 3).toNat = b.toNat + 3 := uint32_add_toNat_no_wrap (by change b.toNat + 3 < 4294967296; omega)
  simp only [readWordLE, hb, beq_self_eq_true, ↓reduceIte]
  rw [writeWordLE_preserves_byte mem mem' a val b ha hw (by omega),
      writeWordLE_preserves_byte mem mem' a val (b + 1) ha hw (by omega),
      writeWordLE_preserves_byte mem mem' a val (b + 2) ha hw (by omega),
      writeWordLE_preserves_byte mem mem' a val (b + 3) ha hw (by omega)]

private theorem stepBytes_at_idx (prog : List Instr) (hwf : ∀ i ∈ prog, i.wf)
    (basePc : UInt32) (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (st : MachineState) (idx : Nat) (x : Instr)
    (hidx : idx < prog.length) (hget : prog[idx]? = some x)
    (hpc : st.pc = basePc + UInt32.ofNat (idx * 4)) :
    stepBytes basePc (encodeProgram prog) st = stepInstr st x := by
  have hpcNat : st.pc.toNat = basePc.toNat + idx * 4 := by
    rw [hpc, uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
        uint32_toNat_ofNat_small (by omega)]
  have hmod : st.pc.toNat % 4 = 0 := by omega
  have hge : ¬(st.pc.toNat < basePc.toNat) := by omega
  have hlen : (encodeProgram prog).length = prog.length * 4 := encodeProgram_length prog
  have hoff : st.pc.toNat - basePc.toNat = idx * 4 := by omega
  have hbound : ¬(idx * 4 + 4 > (encodeProgram prog).length) := by omega
  have heq : prog[idx] = x := by
    have := List.getElem?_eq_getElem hidx
    rw [this] at hget; exact Option.some.inj hget
  have hxwf : x.wf := by rw [← heq]; exact hwf _ (List.getElem_mem hidx)
  unfold stepBytes
  simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hge, hoff, hbound]
  rw [fetchWordAt_encodeProgram prog idx hidx, heq]
  dsimp only
  rw [decodeInstr_encodeInstr x hxwf]

private theorem runSteps_add (basePc : UInt32) (code : List UInt8) (n m : Nat) (st st1 st2 : MachineState)
    (h1 : runSteps basePc code n st = .ok st1)
    (h2 : runSteps basePc code m st1 = .ok st2) :
    runSteps basePc code (n + m) st = .ok st2 := by
  induction n generalizing st with
  | zero =>
      simp only [runSteps] at h1
      cases h1; simpa using h2
  | succ k ih =>
      have hsucc : k + 1 + m = (k + m) + 1 := by omega
      rw [hsucc]
      unfold runSteps at h1 ⊢
      cases hs : stepBytes basePc code st with
      | ok st' =>
          simp only [hs] at h1 ⊢
          exact ih st' h1
      | trap r => simp [hs] at h1
      | outOfFuel => simp [hs] at h1

private theorem runSteps_one (basePc : UInt32) (code : List UInt8) (st st1 : MachineState)
    (h : stepBytes basePc code st = .ok st1) :
    runSteps basePc code 1 st = .ok st1 := by
  simp [runSteps, h]

private theorem runUntilPc_of_runSteps (basePc : UInt32) (code : List UInt8) (stopPc : UInt32)
    (n fuel : Nat) (st0 stF : MachineState)
    (hstopOut : stopPc.toNat < basePc.toNat ∨ basePc.toNat + code.length ≤ stopPc.toNat)
    (hrun : runSteps basePc code n st0 = .ok stF)
    (hfinal : stF.pc = stopPc)
    (hfuel : n ≤ fuel) :
    runUntilPc basePc code stopPc fuel st0 = .ok stF := by
  induction n generalizing fuel st0 with
  | zero =>
      simp only [runSteps] at hrun
      cases hrun
      unfold runUntilPc
      simp [hfinal]
  | succ k ih =>
      cases fuel with
      | zero => omega
      | succ fuel' =>
          unfold runSteps at hrun
          cases hs : stepBytes basePc code st0 with
          | trap r => simp [hs] at hrun
          | outOfFuel => simp [hs] at hrun
          | ok st1 =>
              simp only [hs] at hrun
              have hne : st0.pc ≠ stopPc := by
                intro heq
                unfold stepBytes at hs
                split at hs; · simp at hs
                split at hs; · simp at hs
                dsimp only at hs
                split at hs; · simp at hs
                rename_i _ hlt hbound
                have : st0.pc.toNat = stopPc.toNat := congrArg UInt32.toNat heq
                omega
              unfold runUntilPc
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hs]
              exact ih fuel' st1 hrun (by omega)

/-! ### Part 4: Frame Invariants & Expression Simulation -/

def LocalsMatch (mem : Memory) (spFrame : UInt32) (env : List UInt32) : Prop :=
  ∀ idx (h : idx < env.length), readWordLE mem (spFrame + UInt32.ofNat (idx * 4)) = some env[idx]

def FramePreserved (m0 m1 : Memory) (spFrame : UInt32) (frameBytes : Nat) : Prop :=
  ∀ addr : UInt32, (addr.toNat < spFrame.toNat ∨ spFrame.toNat + frameBytes ≤ addr.toNat) → m1 addr = m0 addr

def TempsPreserved (m0 m1 : Memory) (spFrame : UInt32) (totalLocals d : Nat) : Prop :=
  ∀ t, t < d → readWordLE m1 (spFrame + UInt32.ofNat ((totalLocals + t) * 4)) =
               readWordLE m0 (spFrame + UInt32.ofNat ((totalLocals + t) * 4))

def RegsPreserved (st0 st1 : MachineState) : Prop :=
  readReg st1 regSp = readReg st0 regSp ∧
  readReg st1 regRa = readReg st0 regRa ∧
  (∀ r ∈ calleeSavedRegs, readReg st1 r = readReg st0 r)

private theorem framePreserved_refl (m : Memory) (sp : UInt32) (fb : Nat) :
    FramePreserved m m sp fb := fun _ _ => rfl

private theorem framePreserved_trans {m0 m1 m2 : Memory} {sp : UInt32} {fb : Nat}
    (h1 : FramePreserved m0 m1 sp fb) (h2 : FramePreserved m1 m2 sp fb) :
    FramePreserved m0 m2 sp fb := fun a ha => (h2 a ha).trans (h1 a ha)

private theorem tempsPreserved_refl (m : Memory) (sp : UInt32) (tl d : Nat) :
    TempsPreserved m m sp tl d := fun _ _ => rfl

private theorem tempsPreserved_trans {m0 m1 m2 : Memory} {sp : UInt32} {tl d : Nat}
    (h1 : TempsPreserved m0 m1 sp tl d) (h2 : TempsPreserved m1 m2 sp tl d) :
    TempsPreserved m0 m2 sp tl d := fun t ht => (h2 t ht).trans (h1 t ht)

private theorem tempsPreserved_mono {m0 m1 : Memory} {sp : UInt32} {tl d1 d2 : Nat}
    (hle : d1 ≤ d2) (h : TempsPreserved m0 m1 sp tl d2) :
    TempsPreserved m0 m1 sp tl d1 := fun t ht => h t (by omega)

private theorem regsPreserved_refl (st : MachineState) : RegsPreserved st st :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem regsPreserved_trans {s0 s1 s2 : MachineState}
    (h1 : RegsPreserved s0 s1) (h2 : RegsPreserved s1 s2) : RegsPreserved s0 s2 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2 r hr).trans (h1.2.2 r hr)⟩

private theorem readReg_writeReg_same (st : MachineState) (r : Reg) (v : UInt32) {pc' : UInt32} {m' : Memory} {s' : Nat} (hr : r ≠ 0) :
    readReg { regs := writeReg st r v, pc := pc', mem := m', steps := s' } r = v := by
  simp [readReg, writeReg, hr]

private theorem readReg_writeReg_ne (st : MachineState) (r k : Reg) (v : UInt32) {pc' : UInt32} {m' : Memory} {s' : Nat} (hne : k ≠ r) :
    readReg { regs := writeReg st r v, pc := pc', mem := m', steps := s' } k = readReg st k := by
  by_cases hk0 : k = 0 <;> by_cases hr0 : r = 0 <;> simp [readReg, writeReg, hk0, hr0, hne]

private theorem calleeSaved_ne (r target : Reg) (hr : r ∈ calleeSavedRegs) (h : target ∉ calleeSavedRegs) :
    r ≠ target := fun heq => h (heq ▸ hr)

private theorem regsPreserved_writeA0 (st : MachineState) (v pc' : UInt32) (s' : Nat) :
    RegsPreserved st { st with regs := writeReg st regA0 v, pc := pc', steps := s' } := by
  refine ⟨?_, ?_, ?_⟩
  · exact readReg_writeReg_ne st regA0 regSp v (by decide)
  · exact readReg_writeReg_ne st regA0 regRa v (by decide)
  · intro r hr
    exact readReg_writeReg_ne st regA0 r v (calleeSaved_ne r regA0 hr (by decide))

private theorem regsPreserved_writeT0 (st : MachineState) (v pc' : UInt32) (s' : Nat) :
    RegsPreserved st { st with regs := writeReg st regT0 v, pc := pc', steps := s' } := by
  refine ⟨?_, ?_, ?_⟩
  · exact readReg_writeReg_ne st regT0 regSp v (by decide)
  · exact readReg_writeReg_ne st regT0 regRa v (by decide)
  · intro r hr
    exact readReg_writeReg_ne st regT0 r v (calleeSaved_ne r regT0 hr (by decide))

private theorem regsPreserved_mem_only (st : MachineState) (m' : Memory) (pc' : UInt32) (s' : Nat) :
    RegsPreserved st { st with mem := m', pc := pc', steps := s' } :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem pc_add_four (basePc : UInt32) (idx : Nat) :
    basePc + UInt32.ofNat (idx * 4) + 4 = basePc + UInt32.ofNat ((idx + 1) * 4) := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((basePc.toNat + (idx * 4) % 4294967296) % 4294967296 + 4) % 4294967296 =
         (basePc.toNat + ((idx + 1) * 4) % 4294967296) % 4294967296
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1; omega

private theorem uint32_xor_eq_zero_iff (a b : UInt32) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun x : UInt32 => x.toNat.testBit i) h
    change (a.toNat ^^^ b.toNat).testBit i = (0 : Nat).testBit i at hi
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp [ha, hb] at hi ⊢
  · intro h; subst h
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq
    intro i
    change (a.toNat ^^^ a.toNat).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_xor, Nat.zero_testBit]; cases a.toNat.testBit i <;> rfl

private theorem exec_compileConstA0
    (prog : List Instr) (hwfProg : ∀ i ∈ prog, i.wf)
    (basePc : UInt32) (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (startIdx : Nat) (v : UInt32) (st0 : MachineState)
    (hslice : SliceAt prog (compileConstA0 v) startIdx)
    (hpc0 : st0.pc = basePc + UInt32.ofNat (startIdx * 4)) :
    ∃ n st1,
      n = constInstrCount v ∧
      runSteps basePc (encodeProgram prog) n st0 = .ok st1 ∧
      st1.pc = basePc + UInt32.ofNat ((startIdx + constInstrCount v) * 4) ∧
      readReg st1 regA0 = v ∧
      RegsPreserved st0 st1 ∧
      st1.mem = st0.mem ∧
      st1.steps = st0.steps + n := by
  unfold compileConstA0 at hslice
  unfold constInstrCount
  by_cases hfits : fitsSignedImm12 v = true
  · simp only [hfits, ↓reduceIte] at hslice ⊢
    rcases sliceAt_singleton hslice with ⟨hlt, hget⟩
    have hstep := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ hlt hget hpc0
    have hv : (0 : UInt32) + sext12 (v &&& 0xFFF) = v := by
      simp only [UInt32.zero_add]
      simp only [fitsSignedImm12, Bool.or_eq_true, decide_eq_true_eq] at hfits
      rcases hfits with hlo | hhi
      · exact sext12_of_lt_2048 v hlo
      · exact sext12_of_ge_neg2048 v hhi
    let st1 : MachineState :=
      { st0 with regs := writeReg st0 regA0 (readReg st0 regZero + sext12 (v &&& 0xFFF)),
                 pc := st0.pc + 4, steps := st0.steps + 1 }
    refine ⟨1, st1, rfl, runSteps_one _ _ _ _ (by rw [hstep]; rfl), ?_, ?_, ?_, rfl, rfl⟩
    · simp only [st1, hpc0]; exact pc_add_four basePc startIdx
    · simp only [st1]; rw [readReg_writeReg_same _ regA0 _ (by decide)]; simp [readReg, regZero, hv]
    · exact regsPreserved_writeA0 _ _ _ _
  · simp only [hfits, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
    by_cases hlo : (v &&& 0xFFF == 0) = true
    · simp only [hlo, ↓reduceIte] at hslice ⊢
      rcases sliceAt_singleton hslice with ⟨hlt, hget⟩
      have hstep := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ hlt hget hpc0
      let st1 : MachineState :=
        { st0 with regs := writeReg st0 regA0 v, pc := st0.pc + 4, steps := st0.steps + 1 }
      refine ⟨1, st1, rfl, runSteps_one _ _ _ _ (by rw [hstep]; rfl), ?_, ?_, ?_, rfl, rfl⟩
      · simp only [st1, hpc0]; exact pc_add_four basePc startIdx
      · exact readReg_writeReg_same _ regA0 _ (by decide)
      · exact regsPreserved_writeA0 _ _ _ _
    · simp only [hlo, Bool.false_eq_true, ↓reduceIte] at hslice ⊢
      have hs0 : SliceAt prog [.lui regA0 ((v + 0x800) &&& (0xFFFFF000 : UInt32))] startIdx :=
        sliceAt_left (a := [.lui regA0 ((v + 0x800) &&& (0xFFFFF000 : UInt32))]) (b := [.addi regA0 regA0 (v &&& 0xFFF)]) hslice
      have hs1 : SliceAt prog [.addi regA0 regA0 (v &&& 0xFFF)] (startIdx + 1) :=
        sliceAt_right (a := [.lui regA0 ((v + 0x800) &&& (0xFFFFF000 : UInt32))]) (b := [.addi regA0 regA0 (v &&& 0xFFF)]) hslice
      rcases sliceAt_singleton hs0 with ⟨h0lt, h0get⟩
      rcases sliceAt_singleton hs1 with ⟨h1lt, h1get⟩
      have hstep0 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ h0lt h0get hpc0
      let st1 : MachineState :=
        { st0 with regs := writeReg st0 regA0 ((v + 0x800) &&& (0xFFFFF000 : UInt32)),
                   pc := st0.pc + 4, steps := st0.steps + 1 }
      have hpc1 : st1.pc = basePc + UInt32.ofNat ((startIdx + 1) * 4) := by
        simp only [st1, hpc0]; exact pc_add_four basePc startIdx
      have hstep1 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 (startIdx + 1) _ h1lt h1get hpc1
      let st2 : MachineState :=
        { st1 with regs := writeReg st1 regA0 (readReg st1 regA0 + sext12 (v &&& 0xFFF)),
                   pc := st1.pc + 4, steps := st1.steps + 1 }
      have hrun2 : runSteps basePc (encodeProgram prog) 2 st0 = .ok st2 :=
        runSteps_add _ _ 1 1 st0 st1 st2
          (runSteps_one _ _ _ _ (by rw [hstep0]; rfl))
          (runSteps_one _ _ _ _ (by rw [hstep1]; rfl))
      refine ⟨2, st2, rfl, hrun2, ?_, ?_, ?_, rfl, by simp [st2, st1]⟩
      · simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + 1)
      · simp only [st2]
        rw [readReg_writeReg_same _ regA0 _ (by decide)]
        have ha0 : readReg st1 regA0 = (v + 0x800) &&& (0xFFFFF000 : UInt32) :=
          readReg_writeReg_same _ regA0 _ (by decide)
        rw [ha0, lui_addi_materialize]
      · exact regsPreserved_trans (regsPreserved_writeA0 _ _ _ _) (regsPreserved_writeA0 _ _ _ _)

private theorem exec_compileBinOpT0A0
    (prog : List Instr) (hwfProg : ∀ i ∈ prog, i.wf)
    (basePc : UInt32) (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (startIdx : Nat) (op : BinOp) (oi : List Instr) (lv rv res : UInt32)
    (st0 : MachineState)
    (hcomp : compileBinOpT0A0 op = some oi)
    (heval : evalBinOp op lv rv = some res)
    (hslice : SliceAt prog oi startIdx)
    (hpc0 : st0.pc = basePc + UInt32.ofNat (startIdx * 4))
    (ht0 : readReg st0 regT0 = lv)
    (ha0 : readReg st0 regA0 = rv) :
    ∃ n st1,
      n = binopInstrCount op ∧
      runSteps basePc (encodeProgram prog) n st0 = .ok st1 ∧
      st1.pc = basePc + UInt32.ofNat ((startIdx + binopInstrCount op) * 4) ∧
      readReg st1 regA0 = res ∧
      RegsPreserved st0 st1 ∧
      st1.mem = st0.mem ∧
      st1.steps = st0.steps + n := by
  cases op with
  | divS => simp [compileBinOpT0A0] at hcomp
  | add | sub | and | or | xor | shl | shrU | ltU | gtU =>
      simp [compileBinOpT0A0] at hcomp; subst hcomp
      simp [evalBinOp] at heval; subst heval
      rcases sliceAt_singleton hslice with ⟨hlt, hget⟩
      have hstep := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ hlt hget hpc0
      refine ⟨1, _, rfl, runSteps_one _ _ _ _ (by rw [hstep]; rfl),
              by simp only [hpc0]; exact pc_add_four basePc startIdx,
              ?_, regsPreserved_writeA0 _ _ _ _, rfl, rfl⟩
      rw [readReg_writeReg_same _ regA0 _ (by decide), ht0, ha0]
  | eq =>
      simp [compileBinOpT0A0] at hcomp; subst hcomp
      simp [evalBinOp] at heval; subst heval
      have hs0 := sliceAt_left (a := [.xor regA0 regT0 regA0]) (b := [.sltiu regA0 regA0 1]) hslice
      have hs1 := sliceAt_right (a := [.xor regA0 regT0 regA0]) (b := [.sltiu regA0 regA0 1]) hslice
      rcases sliceAt_singleton hs0 with ⟨h0lt, h0get⟩
      rcases sliceAt_singleton hs1 with ⟨h1lt, h1get⟩
      have hstep0 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ h0lt h0get hpc0
      let st1 : MachineState :=
        { st0 with regs := writeReg st0 regA0 (readReg st0 regT0 ^^^ readReg st0 regA0),
                   pc := st0.pc + 4, steps := st0.steps + 1 }
      have hpc1 : st1.pc = basePc + UInt32.ofNat ((startIdx + 1) * 4) := by
        simp only [st1, hpc0]; exact pc_add_four basePc startIdx
      have hstep1 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 (startIdx + 1) _ h1lt h1get hpc1
      let st2 : MachineState :=
        { st1 with regs := writeReg st1 regA0 (if readReg st1 regA0 < sext12 1 then 1 else 0),
                   pc := st1.pc + 4, steps := st1.steps + 1 }
      have hrun2 := runSteps_add _ _ 1 1 st0 st1 st2
        (runSteps_one _ _ _ _ (by rw [hstep0]; rfl))
        (runSteps_one _ _ _ _ (by rw [hstep1]; rfl))
      refine ⟨2, st2, rfl, hrun2,
              by simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + 1),
              ?_, regsPreserved_trans (regsPreserved_writeA0 _ _ _ _) (regsPreserved_writeA0 _ _ _ _),
              rfl, by simp [st2, st1]⟩
      simp only [st2]
      rw [readReg_writeReg_same _ regA0 _ (by decide)]
      have h1a0 : readReg st1 regA0 = lv ^^^ rv := by
        simp only [st1]; rw [readReg_writeReg_same _ regA0 _ (by decide), ht0, ha0]
      rw [h1a0, show sext12 1 = 1 from by decide]
      by_cases heq : lv = rv
      · subst heq
        have hz : lv ^^^ lv = 0 := (uint32_xor_eq_zero_iff lv lv).mpr rfl
        simp [hz]
      · have hnz : (lv ^^^ rv) ≠ 0 := fun h => heq ((uint32_xor_eq_zero_iff lv rv).mp h)
        have hnlt : ¬((lv ^^^ rv) < 1) := by
          intro hlt1
          have h0 : (lv ^^^ rv).toNat = 0 := by
            have : (lv ^^^ rv).toNat < (1 : UInt32).toNat := hlt1
            change (lv ^^^ rv).toNat < 1 at this; omega
          exact hnz (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
        simp [heq, hnlt]
  | ne =>
      simp [compileBinOpT0A0] at hcomp; subst hcomp
      simp [evalBinOp] at heval; subst heval
      have hs0 := sliceAt_left (a := [.xor regA0 regT0 regA0]) (b := [.sltu regA0 regZero regA0]) hslice
      have hs1 := sliceAt_right (a := [.xor regA0 regT0 regA0]) (b := [.sltu regA0 regZero regA0]) hslice
      rcases sliceAt_singleton hs0 with ⟨h0lt, h0get⟩
      rcases sliceAt_singleton hs1 with ⟨h1lt, h1get⟩
      have hstep0 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ h0lt h0get hpc0
      let st1 : MachineState :=
        { st0 with regs := writeReg st0 regA0 (readReg st0 regT0 ^^^ readReg st0 regA0),
                   pc := st0.pc + 4, steps := st0.steps + 1 }
      have hpc1 : st1.pc = basePc + UInt32.ofNat ((startIdx + 1) * 4) := by
        simp only [st1, hpc0]; exact pc_add_four basePc startIdx
      have hstep1 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 (startIdx + 1) _ h1lt h1get hpc1
      let st2 : MachineState :=
        { st1 with regs := writeReg st1 regA0 (if readReg st1 regZero < readReg st1 regA0 then 1 else 0),
                   pc := st1.pc + 4, steps := st1.steps + 1 }
      have hrun2 := runSteps_add _ _ 1 1 st0 st1 st2
        (runSteps_one _ _ _ _ (by rw [hstep0]; rfl))
        (runSteps_one _ _ _ _ (by rw [hstep1]; rfl))
      refine ⟨2, st2, rfl, hrun2,
              by simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + 1),
              ?_, regsPreserved_trans (regsPreserved_writeA0 _ _ _ _) (regsPreserved_writeA0 _ _ _ _),
              rfl, by simp [st2, st1]⟩
      simp only [st2]
      rw [readReg_writeReg_same _ regA0 _ (by decide)]
      have h1a0 : readReg st1 regA0 = lv ^^^ rv := by
        simp only [st1]; rw [readReg_writeReg_same _ regA0 _ (by decide), ht0, ha0]
      have h1z : readReg st1 regZero = 0 := rfl
      rw [h1a0, h1z]
      by_cases heq : lv = rv
      · subst heq
        have hz : lv ^^^ lv = 0 := (uint32_xor_eq_zero_iff lv lv).mpr rfl
        simp [hz]
      · have hnz : (lv ^^^ rv) ≠ 0 := fun h => heq ((uint32_xor_eq_zero_iff lv rv).mp h)
        have hpos : (0 : UInt32) < (lv ^^^ rv) := by
          have hne0 : (lv ^^^ rv).toNat ≠ 0 := fun h => hnz (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          show (0 : Nat) < (lv ^^^ rv).toNat; omega
        simp [heq, hpos]
  | leU =>
      simp [compileBinOpT0A0] at hcomp; subst hcomp
      simp [evalBinOp] at heval; subst heval
      have hs0 := sliceAt_left (a := [.sltu regA0 regA0 regT0]) (b := [.xori regA0 regA0 1]) hslice
      have hs1 := sliceAt_right (a := [.sltu regA0 regA0 regT0]) (b := [.xori regA0 regA0 1]) hslice
      rcases sliceAt_singleton hs0 with ⟨h0lt, h0get⟩
      rcases sliceAt_singleton hs1 with ⟨h1lt, h1get⟩
      have hstep0 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ h0lt h0get hpc0
      let st1 : MachineState :=
        { st0 with regs := writeReg st0 regA0 (if readReg st0 regA0 < readReg st0 regT0 then 1 else 0),
                   pc := st0.pc + 4, steps := st0.steps + 1 }
      have hpc1 : st1.pc = basePc + UInt32.ofNat ((startIdx + 1) * 4) := by
        simp only [st1, hpc0]; exact pc_add_four basePc startIdx
      have hstep1 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 (startIdx + 1) _ h1lt h1get hpc1
      let st2 : MachineState :=
        { st1 with regs := writeReg st1 regA0 (readReg st1 regA0 ^^^ sext12 1),
                   pc := st1.pc + 4, steps := st1.steps + 1 }
      have hrun2 := runSteps_add _ _ 1 1 st0 st1 st2
        (runSteps_one _ _ _ _ (by rw [hstep0]; rfl))
        (runSteps_one _ _ _ _ (by rw [hstep1]; rfl))
      refine ⟨2, st2, rfl, hrun2,
              by simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + 1),
              ?_, regsPreserved_trans (regsPreserved_writeA0 _ _ _ _) (regsPreserved_writeA0 _ _ _ _),
              rfl, by simp [st2, st1]⟩
      simp only [st2]
      rw [readReg_writeReg_same _ regA0 _ (by decide)]
      have h1a0 : readReg st1 regA0 = if rv < lv then 1 else 0 := by
        simp only [st1]; rw [readReg_writeReg_same _ regA0 _ (by decide), ht0, ha0]
      rw [h1a0, show sext12 1 = 1 from by decide]
      by_cases hle : lv ≤ rv
      · have hnot : ¬(rv < lv) := by
          change ¬(rv.toNat < lv.toNat); change lv.toNat ≤ rv.toNat at hle; omega
        simp [hle, hnot]
      · have hgt : rv < lv := by
          change rv.toNat < lv.toNat; change ¬(lv.toNat ≤ rv.toNat) at hle; omega
        simp [hle, hgt]
  | geU =>
      simp [compileBinOpT0A0] at hcomp; subst hcomp
      simp [evalBinOp] at heval; subst heval
      have hs0 := sliceAt_left (a := [.sltu regA0 regT0 regA0]) (b := [.xori regA0 regA0 1]) hslice
      have hs1 := sliceAt_right (a := [.sltu regA0 regT0 regA0]) (b := [.xori regA0 regA0 1]) hslice
      rcases sliceAt_singleton hs0 with ⟨h0lt, h0get⟩
      rcases sliceAt_singleton hs1 with ⟨h1lt, h1get⟩
      have hstep0 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ h0lt h0get hpc0
      let st1 : MachineState :=
        { st0 with regs := writeReg st0 regA0 (if readReg st0 regT0 < readReg st0 regA0 then 1 else 0),
                   pc := st0.pc + 4, steps := st0.steps + 1 }
      have hpc1 : st1.pc = basePc + UInt32.ofNat ((startIdx + 1) * 4) := by
        simp only [st1, hpc0]; exact pc_add_four basePc startIdx
      have hstep1 := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 (startIdx + 1) _ h1lt h1get hpc1
      let st2 : MachineState :=
        { st1 with regs := writeReg st1 regA0 (readReg st1 regA0 ^^^ sext12 1),
                   pc := st1.pc + 4, steps := st1.steps + 1 }
      have hrun2 := runSteps_add _ _ 1 1 st0 st1 st2
        (runSteps_one _ _ _ _ (by rw [hstep0]; rfl))
        (runSteps_one _ _ _ _ (by rw [hstep1]; rfl))
      refine ⟨2, st2, rfl, hrun2,
              by simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + 1),
              ?_, regsPreserved_trans (regsPreserved_writeA0 _ _ _ _) (regsPreserved_writeA0 _ _ _ _),
              rfl, by simp [st2, st1]⟩
      simp only [st2]
      rw [readReg_writeReg_same _ regA0 _ (by decide)]
      have h1a0 : readReg st1 regA0 = if lv < rv then 1 else 0 := by
        simp only [st1]; rw [readReg_writeReg_same _ regA0 _ (by decide), ht0, ha0]
      rw [h1a0, show sext12 1 = 1 from by decide]
      by_cases hge : lv ≥ rv
      · have hnot : ¬(lv < rv) := by
          change ¬(lv.toNat < rv.toNat); change rv.toNat ≤ lv.toNat at hge; omega
        simp [hge, hnot]
      · have hlt : lv < rv := by
          change lv.toNat < rv.toNat; change ¬(rv.toNat ≤ lv.toNat) at hge; omega
        simp [hge, hlt]

private theorem exec_compileExpr
    (prog : List Instr) (hwfProg : ∀ i ∈ prog, i.wf)
    (basePc : UInt32) (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (spFrame : UInt32) (frameBytes totalLocals d startIdx : Nat)
    (hspAlign : spFrame.toNat % 4 = 0)
    (hspBound : spFrame.toNat + frameBytes ≤ 4294967296)
    (hframeSmall : frameBytes < 2048)
    (e : Expr) (ins : List Instr) (env env' : List UInt32) (res : UInt32)
    (st0 : MachineState)
    (hframeFits : (totalLocals + d + stackDepth e) * 4 ≤ frameBytes)
    (heWf : ExprWellFormed totalLocals e)
    (hnodes : nodeCount e ≤ rv32iMaxExprNodes)
    (hcomp : compileExpr totalLocals d e = some ins)
    (hslice : SliceAt prog ins startIdx)
    (henvLen : env.length = totalLocals)
    (hpc0 : st0.pc = basePc + UInt32.ofNat (startIdx * 4))
    (hsp0 : readReg st0 regSp = spFrame)
    (hloc0 : LocalsMatch st0.mem spFrame env)
    (heval : evalExpr e env = some (res, env')) :
    ∃ n st1,
      n ≤ exprInstrCount e ∧
      runSteps basePc (encodeProgram prog) n st0 = .ok st1 ∧
      st1.pc = basePc + UInt32.ofNat ((startIdx + exprInstrCount e) * 4) ∧
      readReg st1 regA0 = res ∧
      RegsPreserved st0 st1 ∧
      LocalsMatch st1.mem spFrame env' ∧
      TempsPreserved st0.mem st1.mem spFrame totalLocals d ∧
      FramePreserved st0.mem st1.mem spFrame frameBytes ∧
      st1.steps = st0.steps + n := by
  induction e generalizing d startIdx ins env env' res st0 with
  | const v =>
      simp [compileExpr] at hcomp; subst hcomp
      simp [evalExpr] at heval; rcases heval with ⟨rfl, rfl⟩
      rcases exec_compileConstA0 prog hwfProg basePc hbaseAlign hbaseBound startIdx v st0 hslice hpc0 with
        ⟨n, st1, hn, hrun, hpc1, ha0, hregs, hmem, hsteps⟩
      exact ⟨n, st1, by simp [exprInstrCount, hn], hrun, by simpa [exprInstrCount, hn] using hpc1,
             ha0, hregs, by rwa [hmem], by rw [hmem]; exact tempsPreserved_refl _ _ _ _,
             by rw [hmem]; exact framePreserved_refl _ _ _, hsteps⟩
  | localGet idx =>
      simp only [compileExpr, Option.some.injEq] at hcomp; subst hcomp
      simp only [ExprWellFormed, exprWellFormedB, decide_eq_true_eq] at heWf
      have hidx : idx < env.length := by omega
      have hgetE : env[idx]? = some env[idx] := List.getElem?_eq_getElem hidx
      simp only [evalExpr, hgetE, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
      rcases sliceAt_singleton hslice with ⟨hlt, hgetP⟩
      have hstep := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ hlt hgetP hpc0
      have hoffSmall : (UInt32.ofNat (idx * 4)).toNat < 2048 := by
        rw [uint32_toNat_ofNat_small (by omega)]; omega
      have hsext : sext12 (UInt32.ofNat (idx * 4)) = UInt32.ofNat (idx * 4) :=
        sext12_of_lt_2048_direct _ hoffSmall
      have hread : readWordLE st0.mem (readReg st0 regSp + sext12 (UInt32.ofNat (idx * 4))) = some env[idx] := by
        rw [hsp0, hsext]; exact hloc0 idx hidx
      let st1 : MachineState :=
        { st0 with regs := writeReg st0 regA0 env[idx], pc := st0.pc + 4, steps := st0.steps + 1 }
      have hok : stepBytes basePc (encodeProgram prog) st0 = .ok st1 := by
        rw [hstep]; simp only [stepInstr, hread, st1]
      refine ⟨1, st1, by simp [exprInstrCount], runSteps_one _ _ _ _ hok,
              by simp only [st1, hpc0, exprInstrCount]; exact pc_add_four basePc startIdx,
              readReg_writeReg_same _ regA0 _ (by decide), regsPreserved_writeA0 _ _ _ _,
              hloc0, tempsPreserved_refl _ _ _ _, framePreserved_refl _ _ _, rfl⟩
  | localLet idx val body ihv ihb =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true, decide_eq_true_eq] at heWf
      rcases heWf with ⟨⟨hidx, hwfV⟩, hwfB⟩
      simp only [stackDepth, nodeCount] at hframeFits hnodes
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcv : compileExpr totalLocals d val with
      | none => simp [hcv] at hcomp
      | some vi =>
          simp only [hcv, Option.bind_some] at hcomp
          cases hcb : compileExpr totalLocals d body with
          | none => simp [hcb] at hcomp
          | some bi =>
              simp only [hcb, Option.bind_some, Option.some.injEq] at hcomp
              subst hcomp
              simp only [evalExpr, Option.bind_eq_bind] at heval
              cases hev : evalExpr val env with
              | none => simp [hev] at heval
              | some p1 =>
                  rcases p1 with ⟨v1, env1⟩
                  simp only [hev, Option.bind_some] at heval
                  have hlen1 : env1.length = totalLocals := by
                    have := evalExpr_preserves_len val env v1 env1 hev; omega
                  have hidx1 : idx < env1.length := by omega
                  simp only [hidx1, ↓reduceIte] at heval
                  have hlenVi := compileExpr_length totalLocals d val vi hcv
                  have hsV := sliceAt_left (sliceAt_left hslice)
                  have hsSw : SliceAt prog [.sw regSp regA0 (UInt32.ofNat (idx * 4))] (startIdx + exprInstrCount val) :=
                    sliceAt_congr (sliceAt_right (sliceAt_left hslice)) (by omega)
                  have hsB : SliceAt prog bi (startIdx + exprInstrCount val + 1) :=
                    sliceAt_congr (sliceAt_right hslice) (by simp [hlenVi]; omega)
                  rcases ihv d startIdx vi env env1 v1 st0 (by omega) hwfV (by omega) hcv hsV henvLen hpc0 hsp0 hloc0 hev with
                    ⟨nv, st1, hnv, hrun1, hpc1, ha01, hregs1, hloc1, htemps1, hframe1, hsteps1⟩
                  -- Step: sw sp, a0, idx*4
                  rcases sliceAt_singleton hsSw with ⟨hswLt, hswGet⟩
                  have hstepSw := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 _ _ hswLt hswGet hpc1
                  have hidxSmall : (UInt32.ofNat (idx * 4)).toNat < 2048 := by
                    rw [uint32_toNat_ofNat_small (by omega)]; omega
                  have hsext : sext12 (UInt32.ofNat (idx * 4)) = UInt32.ofNat (idx * 4) :=
                    sext12_of_lt_2048_direct _ hidxSmall
                  have haddrNat : (spFrame + UInt32.ofNat (idx * 4)).toNat = spFrame.toNat + idx * 4 := by
                    rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                        uint32_toNat_ofNat_small (by omega)]
                  have haddrAlign : (spFrame + UInt32.ofNat (idx * 4)).toNat % 4 = 0 := by omega
                  rcases readWordLE_writeWordLE_same st1.mem (spFrame + UInt32.ofNat (idx * 4)) v1 haddrAlign with
                    ⟨mem2, hw2, hr2⟩
                  let st2 : MachineState := { st1 with mem := mem2, pc := st1.pc + 4, steps := st1.steps + 1 }
                  have hokSw : stepBytes basePc (encodeProgram prog) st1 = .ok st2 := by
                    rw [hstepSw]; simp only [stepInstr, hregs1.1, hsp0, hsext, ha01, hw2, st2]
                  have hpc2 : st2.pc = basePc + UInt32.ofNat ((startIdx + exprInstrCount val + 1) * 4) := by
                    simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + exprInstrCount val)
                  have hloc2 : LocalsMatch mem2 spFrame (env1.set idx v1) := by
                    intro k hk
                    simp only [List.length_set] at hk
                    by_cases hkeq : k = idx
                    · subst hkeq; simp only [List.getElem_set_self]; exact hr2
                    · simp only [List.getElem_set_ne (Ne.symm hkeq)]
                      have hneAddr : spFrame + UInt32.ofNat (idx * 4) ≠ spFrame + UInt32.ofNat (k * 4) := by
                        apply uint32_ne_of_toNat_ne
                        have hkNat : (spFrame + UInt32.ofNat (k * 4)).toNat = spFrame.toNat + k * 4 := by
                          rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                              uint32_toNat_ofNat_small (by omega)]
                        omega
                      have hkAlign : (spFrame + UInt32.ofNat (k * 4)).toNat % 4 = 0 := by
                        have hkNat : (spFrame + UInt32.ofNat (k * 4)).toNat = spFrame.toNat + k * 4 := by
                          rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                              uint32_toNat_ofNat_small (by omega)]
                        omega
                      rw [readWordLE_writeWordLE_ne st1.mem mem2 _ _ v1 haddrAlign hkAlign hneAddr hw2]
                      exact hloc1 k hk
                  have htemps2 : TempsPreserved st1.mem mem2 spFrame totalLocals d := by
                    intro t ht
                    have htNat : (spFrame + UInt32.ofNat ((totalLocals + t) * 4)).toNat =
                                 spFrame.toNat + (totalLocals + t) * 4 := by
                      rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                          uint32_toNat_ofNat_small (by omega)]
                    have hneAddr : spFrame + UInt32.ofNat (idx * 4) ≠ spFrame + UInt32.ofNat ((totalLocals + t) * 4) :=
                      uint32_ne_of_toNat_ne (by omega)
                    exact readWordLE_writeWordLE_ne st1.mem mem2 _ _ v1 haddrAlign (by omega) hneAddr hw2
                  have hframe2 : FramePreserved st1.mem mem2 spFrame frameBytes := fun a ha =>
                    writeWordLE_preserves_byte st1.mem mem2 _ v1 a haddrAlign hw2 (by omega)
                  -- Execute body
                  have hsp2 : readReg st2 regSp = spFrame := by
                    change readReg st1 regSp = spFrame; rw [hregs1.1, hsp0]
                  rcases ihb d (startIdx + exprInstrCount val + 1) bi (env1.set idx v1) env' res st2
                      (by omega) hwfB (by omega) hcb hsB (by simp [List.length_set, hlen1]) hpc2
                      hsp2 hloc2 heval with
                    ⟨nb, st3, hnb, hrun3, hpc3, ha03, hregs3, hloc3, htemps3, hframe3, hsteps3⟩
                  have hrunAll : runSteps basePc (encodeProgram prog) (nv + 1 + nb) st0 = .ok st3 :=
                    runSteps_add _ _ (nv + 1) nb st0 st2 st3
                      (runSteps_add _ _ nv 1 st0 st1 st2 hrun1 (runSteps_one _ _ _ _ hokSw))
                      hrun3
                  refine ⟨nv + 1 + nb, st3, by simp only [exprInstrCount]; omega, hrunAll, ?_, ha03,
                          regsPreserved_trans hregs1 (regsPreserved_trans (regsPreserved_mem_only _ _ _ _) hregs3),
                          hloc3,
                          tempsPreserved_trans htemps1 (tempsPreserved_trans htemps2 htemps3),
                          framePreserved_trans hframe1 (framePreserved_trans hframe2 hframe3),
                          by simp only [st2] at hsteps3; omega⟩
                  rw [hpc3]; congr 2; simp only [exprInstrCount]; omega
  | binary op l r ihl ihr =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at heWf
      rcases heWf with ⟨⟨_, hwfL⟩, hwfR⟩
      simp only [stackDepth, nodeCount] at hframeFits hnodes
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcl : compileExpr totalLocals d l with
      | none => simp [hcl] at hcomp
      | some li =>
          simp only [hcl, Option.bind_some] at hcomp
          cases hcr : compileExpr totalLocals (d + 1) r with
          | none => simp [hcr] at hcomp
          | some ri =>
              simp only [hcr, Option.bind_some] at hcomp
              cases hco : compileBinOpT0A0 op with
              | none => simp [hco] at hcomp
              | some oi =>
                  simp only [hco, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  simp only [evalExpr, Option.bind_eq_bind] at heval
                  cases hel : evalExpr l env with
                  | none => simp [hel] at heval
                  | some pl =>
                      rcases pl with ⟨lv, env1⟩
                      simp only [hel, Option.bind_some] at heval
                      cases her : evalExpr r env1 with
                      | none => simp [her] at heval
                      | some pr =>
                          rcases pr with ⟨rv, env2⟩
                          simp only [her, Option.bind_some] at heval
                          cases heo : evalBinOp op lv rv with
                          | none => simp [heo] at heval
                          | some opRes =>
                              simp only [heo, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at heval
                              rcases heval with ⟨rfl, rfl⟩
                              have hlen1 : env1.length = totalLocals := by
                                have := evalExpr_preserves_len l env lv env1 hel; omega
                              have hlen2 : env2.length = totalLocals := by
                                have := evalExpr_preserves_len r env1 rv env2 her; omega
                              have hlenLi := compileExpr_length totalLocals d l li hcl
                              have hlenRi := compileExpr_length totalLocals (d + 1) r ri hcr
                              let tempOff := UInt32.ofNat ((totalLocals + d) * 4)
                              have hsL := sliceAt_left (sliceAt_left (sliceAt_left (sliceAt_left hslice)))
                              have hsSw : SliceAt prog [.sw regSp regA0 tempOff] (startIdx + exprInstrCount l) :=
                                sliceAt_congr (sliceAt_right (sliceAt_left (sliceAt_left (sliceAt_left hslice)))) (by omega)
                              have hsR : SliceAt prog ri (startIdx + exprInstrCount l + 1) :=
                                sliceAt_congr (sliceAt_right (sliceAt_left (sliceAt_left hslice))) (by simp [hlenLi]; omega)
                              have hsLw : SliceAt prog [.lw regT0 regSp tempOff]
                                  (startIdx + exprInstrCount l + 1 + exprInstrCount r) :=
                                sliceAt_congr (sliceAt_right (sliceAt_left hslice)) (by simp [hlenLi, hlenRi]; omega)
                              have hsOp : SliceAt prog oi
                                  (startIdx + exprInstrCount l + 1 + exprInstrCount r + 1) :=
                                sliceAt_congr (sliceAt_right hslice) (by simp [hlenLi, hlenRi]; omega)
                              -- 1. Execute l
                              rcases ihl d startIdx li env env1 lv st0 (by omega) hwfL (by omega) hcl hsL
                                  henvLen hpc0 hsp0 hloc0 hel with
                                ⟨nl, st1, hnl, hrun1, hpc1, ha01, hregs1, hloc1, htemps1, hframe1, hsteps1⟩
                              -- 2. Execute sw sp, a0, tempOff
                              rcases sliceAt_singleton hsSw with ⟨hswLt, hswGet⟩
                              have hstepSw := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 _ _ hswLt hswGet hpc1
                              have htempSmall : tempOff.toNat < 2048 := by
                                simp only [tempOff]; rw [uint32_toNat_ofNat_small (by omega)]; omega
                              have hsext : sext12 tempOff = tempOff := sext12_of_lt_2048_direct _ htempSmall
                              have htempAddrNat : (spFrame + tempOff).toNat = spFrame.toNat + (totalLocals + d) * 4 := by
                                simp only [tempOff]
                                rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                                    uint32_toNat_ofNat_small (by omega)]
                              have htempAlign : (spFrame + tempOff).toNat % 4 = 0 := by omega
                              rcases readWordLE_writeWordLE_same st1.mem (spFrame + tempOff) lv htempAlign with
                                ⟨mem2, hw2, hr2⟩
                              let st2 : MachineState := { st1 with mem := mem2, pc := st1.pc + 4, steps := st1.steps + 1 }
                              have hokSw : stepBytes basePc (encodeProgram prog) st1 = .ok st2 := by
                                rw [hstepSw]; simp [stepInstr, hregs1.1, hsp0, hsext, ha01, hw2, st2]
                              have hpc2 : st2.pc = basePc + UInt32.ofNat ((startIdx + exprInstrCount l + 1) * 4) := by
                                simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + exprInstrCount l)
                              have hloc2 : LocalsMatch mem2 spFrame env1 := by
                                intro k hk
                                have hkNat : (spFrame + UInt32.ofNat (k * 4)).toNat = spFrame.toNat + k * 4 := by
                                  rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                                      uint32_toNat_ofNat_small (by omega)]
                                have hne : spFrame + tempOff ≠ spFrame + UInt32.ofNat (k * 4) :=
                                  uint32_ne_of_toNat_ne (by omega)
                                rw [readWordLE_writeWordLE_ne st1.mem mem2 _ _ lv htempAlign (by omega) hne hw2]
                                exact hloc1 k hk
                              have htemps2 : TempsPreserved st1.mem mem2 spFrame totalLocals d := by
                                intro t ht
                                have htNat : (spFrame + UInt32.ofNat ((totalLocals + t) * 4)).toNat =
                                             spFrame.toNat + (totalLocals + t) * 4 := by
                                  rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                                      uint32_toNat_ofNat_small (by omega)]
                                have hne : spFrame + tempOff ≠ spFrame + UInt32.ofNat ((totalLocals + t) * 4) :=
                                  uint32_ne_of_toNat_ne (by omega)
                                exact readWordLE_writeWordLE_ne st1.mem mem2 _ _ lv htempAlign (by omega) hne hw2
                              have hframe2 : FramePreserved st1.mem mem2 spFrame frameBytes := fun a ha =>
                                writeWordLE_preserves_byte st1.mem mem2 _ lv a htempAlign hw2 (by omega)
                              -- 3. Execute r at temp depth d + 1
                              have hsp2 : readReg st2 regSp = spFrame := by
                                change readReg st1 regSp = spFrame; rw [hregs1.1, hsp0]
                              rcases ihr (d + 1) (startIdx + exprInstrCount l + 1) ri env1 env2 rv st2
                                  (by omega) hwfR (by omega) hcr hsR hlen1 hpc2
                                  hsp2 hloc2 her with
                                ⟨nr, st3, hnr, hrun3, hpc3, ha03, hregs3, hloc3, htemps3, hframe3, hsteps3⟩
                              -- 4. Execute lw t0, sp, tempOff
                              rcases sliceAt_singleton hsLw with ⟨hlwLt, hlwGet⟩
                              have hstepLw := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st3 _ _ hlwLt hlwGet hpc3
                              have hreadLv : readWordLE st3.mem (readReg st3 regSp + sext12 tempOff) = some lv := by
                                have hsp3 : readReg st3 regSp = spFrame := by rw [hregs3.1, hsp2]
                                rw [hsp3, hsext]
                                have htD := htemps3 d (by omega)
                                rw [htD]; exact hr2
                              let st4 : MachineState :=
                                { st3 with regs := writeReg st3 regT0 lv, pc := st3.pc + 4, steps := st3.steps + 1 }
                              have hokLw : stepBytes basePc (encodeProgram prog) st3 = .ok st4 := by
                                rw [hstepLw]; simp only [stepInstr, hreadLv, st4]
                              have hpc4 : st4.pc = basePc + UInt32.ofNat ((startIdx + exprInstrCount l + 1 + exprInstrCount r + 1) * 4) := by
                                simp only [st4, hpc3]; exact pc_add_four basePc (startIdx + exprInstrCount l + 1 + exprInstrCount r)
                              -- 5. Execute compileBinOpT0A0 op
                              have ht04 : readReg st4 regT0 = lv := readReg_writeReg_same _ regT0 _ (by decide)
                              have ha04 : readReg st4 regA0 = rv := by
                                rw [readReg_writeReg_ne _ regT0 regA0 lv (by decide)]; exact ha03
                              rcases exec_compileBinOpT0A0 prog hwfProg basePc hbaseAlign hbaseBound
                                  (startIdx + exprInstrCount l + 1 + exprInstrCount r + 1) op oi lv rv opRes st4
                                  hco heo hsOp hpc4 ht04 ha04 with
                                ⟨no, st5, hno, hrun5, hpc5, ha05, hregs5, hmem5, hsteps5⟩
                              have hrunAll : runSteps basePc (encodeProgram prog) (nl + 1 + nr + 1 + no) st0 = .ok st5 :=
                                runSteps_add _ _ (nl + 1 + nr + 1) no st0 st4 st5
                                  (runSteps_add _ _ (nl + 1 + nr) 1 st0 st3 st4
                                    (runSteps_add _ _ (nl + 1) nr st0 st2 st3
                                      (runSteps_add _ _ nl 1 st0 st1 st2 hrun1 (runSteps_one _ _ _ _ hokSw))
                                      hrun3)
                                    (runSteps_one _ _ _ _ hokLw))
                                  hrun5
                              refine ⟨nl + 1 + nr + 1 + no, st5, by simp only [exprInstrCount]; omega, hrunAll, ?_, ha05,
                                      regsPreserved_trans hregs1 (regsPreserved_trans (regsPreserved_mem_only _ _ _ _)
                                        (regsPreserved_trans hregs3 (regsPreserved_trans (regsPreserved_writeT0 _ _ _ _) hregs5))),
                                      by rw [hmem5]; exact hloc3,
                                      by rw [hmem5]; exact tempsPreserved_trans htemps1
                                           (tempsPreserved_trans htemps2 (tempsPreserved_mono (by omega) htemps3)),
                                      by rw [hmem5]; exact framePreserved_trans hframe1
                                           (framePreserved_trans hframe2 hframe3),
                                      by simp only [st4, st2] at hsteps5 hsteps3; omega⟩
                              rw [hpc5]; congr 2; simp only [exprInstrCount]; omega
  | ifElse c t e ihc iht ihe =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at heWf
      rcases heWf with ⟨⟨hwfC, hwfT⟩, hwfE⟩
      simp only [stackDepth, nodeCount, rv32iMaxExprNodes] at hframeFits hnodes
      simp only [compileExpr, Option.bind_eq_bind] at hcomp
      cases hcc : compileExpr totalLocals d c with
      | none => simp [hcc] at hcomp
      | some ci =>
          simp only [hcc, Option.bind_some] at hcomp
          cases hct : compileExpr totalLocals d t with
          | none => simp [hct] at hcomp
          | some ti =>
              simp only [hct, Option.bind_some] at hcomp
              cases hce : compileExpr totalLocals d e with
              | none => simp [hce] at hcomp
              | some ei =>
                  simp only [hce, Option.bind_some, Option.some.injEq] at hcomp
                  subst hcomp
                  simp only [evalExpr, Option.bind_eq_bind] at heval
                  cases hec : evalExpr c env with
                  | none => simp [hec] at heval
                  | some pc1 =>
                      rcases pc1 with ⟨cv, env1⟩
                      simp only [hec, Option.bind_some] at heval
                      have hlen1 : env1.length = totalLocals := by
                        have := evalExpr_preserves_len c env cv env1 hec; omega
                      have hlenCi := compileExpr_length totalLocals d c ci hcc
                      have hlenTi := compileExpr_length totalLocals d t ti hct
                      have hbt := exprInstrCount_bound t
                      have hbe := exprInstrCount_bound e
                      let elseRel := UInt32.ofNat ((exprInstrCount t + 2) * 4)
                      let joinRel := UInt32.ofNat ((exprInstrCount e + 1) * 4)
                      have hsC := sliceAt_left (sliceAt_left (sliceAt_left (sliceAt_left hslice)))
                      have hsBeq : SliceAt prog [.beq regA0 regZero elseRel] (startIdx + exprInstrCount c) :=
                        sliceAt_congr (sliceAt_right (sliceAt_left (sliceAt_left (sliceAt_left hslice)))) (by omega)
                      have hsT : SliceAt prog ti (startIdx + exprInstrCount c + 1) :=
                        sliceAt_congr (sliceAt_right (sliceAt_left (sliceAt_left hslice))) (by simp [hlenCi]; omega)
                      have hsJal : SliceAt prog [.jal regZero joinRel]
                          (startIdx + exprInstrCount c + 1 + exprInstrCount t) :=
                        sliceAt_congr (sliceAt_right (sliceAt_left hslice)) (by simp [hlenCi, hlenTi]; omega)
                      have hsE : SliceAt prog ei (startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) :=
                        sliceAt_congr (sliceAt_right hslice) (by simp [hlenCi, hlenTi]; omega)
                      -- 1. Execute condition c
                      rcases ihc d startIdx ci env env1 cv st0 (by omega) hwfC (by simp only [rv32iMaxExprNodes]; omega) hcc hsC
                          henvLen hpc0 hsp0 hloc0 hec with
                        ⟨nc, st1, hnc, hrun1, hpc1, ha01, hregs1, hloc1, htemps1, hframe1, hsteps1⟩
                      -- 2. Execute beq a0, zero, elseRel
                      rcases sliceAt_singleton hsBeq with ⟨hbLt, hbGet⟩
                      have hstepBeq := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st1 _ _ hbLt hbGet hpc1
                      have hsp1 : readReg st1 regSp = spFrame := by rw [hregs1.1, hsp0]
                      split at heval
                      · -- Branch NOT taken: execute then-branch + jal join
                        rename_i hnz
                        have hpcNotTaken : (st1.pc + 4).toNat % 4 = 0 := by
                          rw [hpc1, pc_add_four]
                          have : (basePc + UInt32.ofNat ((startIdx + exprInstrCount c + 1) * 4)).toNat =
                                 basePc.toNat + (startIdx + exprInstrCount c + 1) * 4 := by
                            have hltP := hsT.1
                            rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                                uint32_toNat_ofNat_small (by omega)]
                          omega
                        let st2 : MachineState := { st1 with pc := st1.pc + 4, steps := st1.steps + 1 }
                        have hokBeq : stepBytes basePc (encodeProgram prog) st1 = .ok st2 := by
                          rw [hstepBeq]
                          have hne0 : (readReg st1 regA0 == readReg st1 regZero) = false := by
                            rw [ha01]; exact beq_false_of_ne hnz
                          simp only [stepInstr, hne0, Bool.false_eq_true, ↓reduceIte, hpcNotTaken, beq_self_eq_true, st2]
                        have hpc2 : st2.pc = basePc + UInt32.ofNat ((startIdx + exprInstrCount c + 1) * 4) := by
                          simp only [st2, hpc1]; exact pc_add_four basePc (startIdx + exprInstrCount c)
                        rcases iht d (startIdx + exprInstrCount c + 1) ti env1 env' res st2
                            (by omega) hwfT (by simp only [rv32iMaxExprNodes]; omega) hct hsT hlen1 hpc2 hsp1 hloc1 heval with
                          ⟨nt, st3, hnt, hrun3, hpc3, ha03, hregs3, hloc3, htemps3, hframe3, hsteps3⟩
                        -- 3. Execute jal zero, joinRel
                        rcases sliceAt_singleton hsJal with ⟨hjLt, hjGet⟩
                        have hstepJal := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st3 _ _ hjLt hjGet hpc3
                        have hsextJ : sext21 joinRel = joinRel := by
                          apply sext21_of_lt_1048576
                          simp only [joinRel]; rw [uint32_toNat_ofNat_small (by omega)]; omega
                        have hpcJoin : st3.pc + sext21 joinRel =
                            basePc + UInt32.ofNat ((startIdx + exprInstrCount (.ifElse c t e)) * 4) := by
                          rw [hpc3, hsextJ]
                          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                          simp only [joinRel, exprInstrCount]
                          change ((basePc.toNat + ((startIdx + exprInstrCount c + 1 + exprInstrCount t) * 4) % 4294967296) % 4294967296 +
                                  ((exprInstrCount e + 1) * 4) % 4294967296) % 4294967296 =
                                 (basePc.toNat + ((startIdx + (2 + exprInstrCount c + exprInstrCount t + exprInstrCount e)) * 4) % 4294967296) % 4294967296
                          rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
                          congr 1; omega
                        have hpcJoinAlign : (st3.pc + sext21 joinRel).toNat % 4 = 0 := by
                          rw [hpcJoin]
                          have hlenEi := compileExpr_length totalLocals d e ei hce
                          have hltEnd : startIdx + exprInstrCount (.ifElse c t e) ≤ prog.length := by
                            have := hsE.1; simp only [exprInstrCount]; omega
                          have : (basePc + UInt32.ofNat ((startIdx + exprInstrCount (.ifElse c t e)) * 4)).toNat =
                                 basePc.toNat + (startIdx + exprInstrCount (.ifElse c t e)) * 4 := by
                            rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                                uint32_toNat_ofNat_small (by omega)]
                          omega
                        let st4 : MachineState :=
                          { st3 with regs := writeReg st3 regZero (st3.pc + 4),
                                     pc := st3.pc + sext21 joinRel, steps := st3.steps + 1 }
                        have hokJal : stepBytes basePc (encodeProgram prog) st3 = .ok st4 := by
                          rw [hstepJal]; simp only [stepInstr, hpcJoinAlign, beq_self_eq_true, ↓reduceIte, st4]
                        have hwr0 : writeReg st3 regZero (st3.pc + 4) = st3.regs := rfl
                        have hrunAll := runSteps_add _ _ (nc + 1 + nt) 1 st0 st3 st4
                          (runSteps_add _ _ (nc + 1) nt st0 st2 st3
                            (runSteps_add _ _ nc 1 st0 st1 st2 hrun1 (runSteps_one _ _ _ _ hokBeq))
                            hrun3)
                          (runSteps_one _ _ _ _ hokJal)
                        refine ⟨nc + 1 + nt + 1, st4, by simp only [exprInstrCount]; omega, hrunAll, hpcJoin,
                                by simpa [st4, readReg, hwr0] using ha03,
                                regsPreserved_trans hregs1 (regsPreserved_trans (regsPreserved_mem_only _ _ _ _)
                                  (regsPreserved_trans hregs3 ⟨by simp [st4, readReg, hwr0],
                                                               by simp [st4, readReg, hwr0],
                                                               fun r _ => by simp [st4, readReg, hwr0]⟩)),
                                hloc3, tempsPreserved_trans htemps1 htemps3,
                                framePreserved_trans hframe1 hframe3,
                                by simp only [st4, st2] at hsteps3 ⊢; omega⟩
                      · -- Branch TAKEN: jump directly to else-branch
                        rename_i hnz
                        have hcv0 : cv = 0 := Classical.not_not.mp hnz
                        have hsextB : sext13 elseRel = elseRel := by
                          apply sext13_of_lt_4096
                          simp only [elseRel]; rw [uint32_toNat_ofNat_small (by omega)]; omega
                        have hpcElse : st1.pc + sext13 elseRel =
                            basePc + UInt32.ofNat ((startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) * 4) := by
                          rw [hpc1, hsextB]
                          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                          simp only [elseRel]
                          change ((basePc.toNat + ((startIdx + exprInstrCount c) * 4) % 4294967296) % 4294967296 +
                                  ((exprInstrCount t + 2) * 4) % 4294967296) % 4294967296 =
                                 (basePc.toNat + ((startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) * 4) % 4294967296) % 4294967296
                          rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
                          congr 1; omega
                        have hpcElseAlign : (st1.pc + sext13 elseRel).toNat % 4 = 0 := by
                          rw [hpcElse]
                          have hltE := hsE.1
                          have : (basePc + UInt32.ofNat ((startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) * 4)).toNat =
                                 basePc.toNat + (startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) * 4 := by
                            rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                                uint32_toNat_ofNat_small (by omega)]
                          omega
                        let st2 : MachineState := { st1 with pc := st1.pc + sext13 elseRel, steps := st1.steps + 1 }
                        have hokBeq : stepBytes basePc (encodeProgram prog) st1 = .ok st2 := by
                          rw [hstepBeq]
                          have heq0 : (readReg st1 regA0 == readReg st1 regZero) = true := by
                            rw [ha01, hcv0]; rfl
                          simp only [stepInstr, heq0, ↓reduceIte, hpcElseAlign, beq_self_eq_true, st2]
                        rcases ihe d (startIdx + exprInstrCount c + 1 + exprInstrCount t + 1) ei env1 env' res st2
                            (by omega) hwfE (by simp only [rv32iMaxExprNodes]; omega) hce hsE hlen1 hpcElse hsp1 hloc1 heval with
                          ⟨ne, st3, hne, hrun3, hpc3, ha03, hregs3, hloc3, htemps3, hframe3, hsteps3⟩
                        have hrunAll := runSteps_add _ _ (nc + 1) ne st0 st2 st3
                          (runSteps_add _ _ nc 1 st0 st1 st2 hrun1 (runSteps_one _ _ _ _ hokBeq))
                          hrun3
                        refine ⟨nc + 1 + ne, st3, by simp only [exprInstrCount]; omega, hrunAll, ?_, ha03,
                                regsPreserved_trans hregs1 (regsPreserved_trans (regsPreserved_mem_only _ _ _ _) hregs3),
                                hloc3, tempsPreserved_trans htemps1 htemps3,
                                framePreserved_trans hframe1 hframe3,
                                by simp only [st2] at hsteps3; omega⟩
                        rw [hpc3]; congr 2; simp only [exprInstrCount]; omega
  | unsupported _ => simp [compileExpr] at hcomp

/-! ### Part 5: Prologue, Epilogue, and Full Module End-to-End Semantic Preservation -/

private theorem exec_store_slot
    (prog : List Instr) (hwfProg : ∀ i ∈ prog, i.wf)
    (basePc : UInt32) (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (spFrame : UInt32) (frameBytes idx startIdx : Nat) (srcReg : Reg) (val : UInt32)
    (st0 : MachineState)
    (hspAlign : spFrame.toNat % 4 = 0)
    (hspBound : spFrame.toNat + frameBytes ≤ 4294967296)
    (hidxBound : (idx + 1) * 4 ≤ frameBytes)
    (hframeSmall : frameBytes < 2048)
    (hslice : SliceAt prog [.sw regSp srcReg (UInt32.ofNat (idx * 4))] startIdx)
    (hpc0 : st0.pc = basePc + UInt32.ofNat (startIdx * 4))
    (hsp0 : readReg st0 regSp = spFrame)
    (hval : readReg st0 srcReg = val) :
    ∃ st1,
      runSteps basePc (encodeProgram prog) 1 st0 = .ok st1 ∧
      st1.pc = basePc + UInt32.ofNat ((startIdx + 1) * 4) ∧
      st1.regs = st0.regs ∧
      readWordLE st1.mem (spFrame + UInt32.ofNat (idx * 4)) = some val ∧
      (∀ k, k ≠ idx → (k + 1) * 4 ≤ frameBytes →
        readWordLE st1.mem (spFrame + UInt32.ofNat (k * 4)) =
        readWordLE st0.mem (spFrame + UInt32.ofNat (k * 4))) ∧
      FramePreserved st0.mem st1.mem spFrame frameBytes ∧
      st1.steps = st0.steps + 1 := by
  rcases sliceAt_singleton hslice with ⟨hlt, hget⟩
  have hstep := stepBytes_at_idx prog hwfProg basePc hbaseAlign hbaseBound st0 startIdx _ hlt hget hpc0
  have hsext : sext12 (UInt32.ofNat (idx * 4)) = UInt32.ofNat (idx * 4) := by
    apply sext12_of_lt_2048_direct; rw [uint32_toNat_ofNat_small (by omega)]; omega
  have haddrNat : (spFrame + UInt32.ofNat (idx * 4)).toNat = spFrame.toNat + idx * 4 := by
    rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
        uint32_toNat_ofNat_small (by omega)]
  have haddrAlign : (spFrame + UInt32.ofNat (idx * 4)).toNat % 4 = 0 := by omega
  rcases readWordLE_writeWordLE_same st0.mem (spFrame + UInt32.ofNat (idx * 4)) val haddrAlign with
    ⟨mem1, hw1, hr1⟩
  let st1 : MachineState := { st0 with mem := mem1, pc := st0.pc + 4, steps := st0.steps + 1 }
  have hok : stepBytes basePc (encodeProgram prog) st0 = .ok st1 := by
    rw [hstep]; simp only [stepInstr, hsp0, hsext, hval, hw1, st1]
  refine ⟨st1, runSteps_one _ _ _ _ hok,
          by simp only [st1, hpc0]; exact pc_add_four basePc startIdx, rfl, hr1, ?_, ?_, rfl⟩
  · intro k hkne hkB
    have hkNat : (spFrame + UInt32.ofNat (k * 4)).toNat = spFrame.toNat + k * 4 := by
      rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
          uint32_toNat_ofNat_small (by omega)]
    have hne : spFrame + UInt32.ofNat (idx * 4) ≠ spFrame + UInt32.ofNat (k * 4) :=
      uint32_ne_of_toNat_ne (by omega)
    exact readWordLE_writeWordLE_ne st0.mem mem1 _ _ val haddrAlign (by omega) hne hw1
  · intro a ha
    exact writeWordLE_preserves_byte st0.mem mem1 _ val a haddrAlign hw1 (by omega)

private theorem exec_paramStores
    (prog : List Instr) (hwfProg : ∀ i ∈ prog, i.wf)
    (basePc : UInt32) (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (spFrame : UInt32) (frameBytes paramCount startIdx : Nat)
    (args : List UInt32) (st0 : MachineState)
    (hspAlign : spFrame.toNat % 4 = 0)
    (hspBound : spFrame.toNat + frameBytes ≤ 4294967296)
    (hp : paramCount ≤ 4)
    (hframeFits : paramCount * 4 ≤ frameBytes)
    (hframeSmall : frameBytes < 2048)
    (hargsLen : args.length = paramCount)
    (hargsRegs : ∀ k (hk : k < paramCount), readReg st0 (10 + k) = args[k]'(by omega))
    (hslice : SliceAt prog (compileParamStores paramCount) startIdx)
    (hpc0 : st0.pc = basePc + UInt32.ofNat (startIdx * 4))
    (hsp0 : readReg st0 regSp = spFrame) :
    ∃ st1,
      runSteps basePc (encodeProgram prog) paramCount st0 = .ok st1 ∧
      st1.pc = basePc + UInt32.ofNat ((startIdx + paramCount) * 4) ∧
      st1.regs = st0.regs ∧
      (∀ k (hk : k < paramCount), readWordLE st1.mem (spFrame + UInt32.ofNat (k * 4)) = some (args[k]'(by omega))) ∧
      FramePreserved st0.mem st1.mem spFrame frameBytes ∧
      st1.steps = st0.steps + paramCount := by
  match paramCount, hp with
  | 0, _ =>
      exact ⟨st0, rfl, by simpa using hpc0, rfl, fun k hk => by omega, framePreserved_refl _ _ _, by omega⟩
  | 1, _ =>
      simp only [compileParamStores] at hslice
      have hs0 : SliceAt prog [.sw regSp regA0 (UInt32.ofNat (0 * 4))] startIdx := by simpa using hslice
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 0 startIdx regA0 (args[0]'(by omega)) st0
          hspAlign hspBound (by omega) hframeSmall hs0 hpc0 hsp0 (hargsRegs 0 (by omega)) with
        ⟨st1, hrun1, hpc1, hregs1, hr1, _, hfr1, hst1⟩
      refine ⟨st1, hrun1, hpc1, hregs1, ?_, hfr1, hst1⟩
      intro k hk; cases k with | zero => exact hr1 | succ _ => omega
  | 2, _ =>
      simp only [compileParamStores] at hslice
      have hs0 : SliceAt prog [.sw regSp regA0 (UInt32.ofNat (0 * 4))] startIdx :=
        sliceAt_left (a := [.sw regSp regA0 0]) (b := [.sw regSp regA1 4]) (by simpa using hslice)
      have hs1 : SliceAt prog [.sw regSp regA1 (UInt32.ofNat (1 * 4))] (startIdx + 1) :=
        sliceAt_right (a := [.sw regSp regA0 0]) (b := [.sw regSp regA1 4]) (by simpa using hslice)
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 0 startIdx regA0 (args[0]'(by omega)) st0
          hspAlign hspBound (by omega) hframeSmall hs0 hpc0 hsp0 (hargsRegs 0 (by omega)) with
        ⟨st1, hrun1, hpc1, hregs1, hr0, _, hfr1, hst1⟩
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 1 (startIdx + 1) regA1 (args[1]'(by omega)) st1
          hspAlign hspBound (by omega) hframeSmall hs1 hpc1 (by simp [readReg, hregs1]; exact hsp0)
          (by simp [readReg, hregs1]; exact hargsRegs 1 (by omega)) with
        ⟨st2, hrun2, hpc2, hregs2, hr1, hpres1, hfr2, hst2⟩
      refine ⟨st2, runSteps_add _ _ 1 1 st0 st1 st2 hrun1 hrun2, by simpa [Nat.add_assoc] using hpc2,
              hregs2.trans hregs1, ?_, framePreserved_trans hfr1 hfr2, by omega⟩
      intro k hk
      match k, hk with
      | 0, _ => rw [hpres1 0 (by omega) (by omega)]; exact hr0
      | 1, _ => exact hr1
  | 3, _ =>
      simp only [compileParamStores] at hslice
      have hs012 : SliceAt prog ([.sw regSp regA0 0] ++ [.sw regSp regA1 4] ++ [.sw regSp regA2 8]) startIdx := by simpa using hslice
      have hs0 : SliceAt prog [.sw regSp regA0 (UInt32.ofNat (0 * 4))] startIdx := sliceAt_left (sliceAt_left hs012)
      have hs1 : SliceAt prog [.sw regSp regA1 (UInt32.ofNat (1 * 4))] (startIdx + 1) := sliceAt_right (sliceAt_left hs012)
      have hs2 : SliceAt prog [.sw regSp regA2 (UInt32.ofNat (2 * 4))] (startIdx + 2) := sliceAt_right hs012
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 0 startIdx regA0 (args[0]'(by omega)) st0
          hspAlign hspBound (by omega) hframeSmall hs0 hpc0 hsp0 (hargsRegs 0 (by omega)) with
        ⟨st1, hrun1, hpc1, hregs1, hr0, _, hfr1, hst1⟩
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 1 (startIdx + 1) regA1 (args[1]'(by omega)) st1
          hspAlign hspBound (by omega) hframeSmall hs1 hpc1 (by simp [readReg, hregs1]; exact hsp0)
          (by simp [readReg, hregs1]; exact hargsRegs 1 (by omega)) with
        ⟨st2, hrun2, hpc2, hregs2, hr1, hpres1, hfr2, hst2⟩
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 2 (startIdx + 2) regA2 (args[2]'(by omega)) st2
          hspAlign hspBound (by omega) hframeSmall hs2 (by simpa [Nat.add_assoc] using hpc2)
          (by simp [readReg, hregs2, hregs1]; exact hsp0)
          (by simp [readReg, hregs2, hregs1]; exact hargsRegs 2 (by omega)) with
        ⟨st3, hrun3, hpc3, hregs3, hr2, hpres2, hfr3, hst3⟩
      refine ⟨st3, runSteps_add _ _ 2 1 st0 st2 st3 (runSteps_add _ _ 1 1 st0 st1 st2 hrun1 hrun2) hrun3,
              by simpa [Nat.add_assoc] using hpc3, hregs3.trans (hregs2.trans hregs1), ?_,
              framePreserved_trans hfr1 (framePreserved_trans hfr2 hfr3), by omega⟩
      intro k hk
      match k, hk with
      | 0, _ => rw [hpres2 0 (by omega) (by omega), hpres1 0 (by omega) (by omega)]; exact hr0
      | 1, _ => rw [hpres2 1 (by omega) (by omega)]; exact hr1
      | 2, _ => exact hr2
  | 4, _ =>
      simp only [compileParamStores] at hslice
      have hsAll : SliceAt prog ([.sw regSp regA0 0] ++ [.sw regSp regA1 4] ++ [.sw regSp regA2 8] ++ [.sw regSp regA3 12]) startIdx := by
        simpa using hslice
      have hs0 : SliceAt prog [.sw regSp regA0 (UInt32.ofNat (0 * 4))] startIdx := sliceAt_left (sliceAt_left (sliceAt_left hsAll))
      have hs1 : SliceAt prog [.sw regSp regA1 (UInt32.ofNat (1 * 4))] (startIdx + 1) := sliceAt_right (sliceAt_left (sliceAt_left hsAll))
      have hs2 : SliceAt prog [.sw regSp regA2 (UInt32.ofNat (2 * 4))] (startIdx + 2) := sliceAt_right (sliceAt_left hsAll)
      have hs3 : SliceAt prog [.sw regSp regA3 (UInt32.ofNat (3 * 4))] (startIdx + 3) := sliceAt_right hsAll
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 0 startIdx regA0 (args[0]'(by omega)) st0
          hspAlign hspBound (by omega) hframeSmall hs0 hpc0 hsp0 (hargsRegs 0 (by omega)) with
        ⟨st1, hrun1, hpc1, hregs1, hr0, _, hfr1, hst1⟩
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 1 (startIdx + 1) regA1 (args[1]'(by omega)) st1
          hspAlign hspBound (by omega) hframeSmall hs1 hpc1 (by simp [readReg, hregs1]; exact hsp0)
          (by simp [readReg, hregs1]; exact hargsRegs 1 (by omega)) with
        ⟨st2, hrun2, hpc2, hregs2, hr1, hpres1, hfr2, hst2⟩
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 2 (startIdx + 2) regA2 (args[2]'(by omega)) st2
          hspAlign hspBound (by omega) hframeSmall hs2 (by simpa [Nat.add_assoc] using hpc2)
          (by simp [readReg, hregs2, hregs1]; exact hsp0)
          (by simp [readReg, hregs2, hregs1]; exact hargsRegs 2 (by omega)) with
        ⟨st3, hrun3, hpc3, hregs3, hr2, hpres2, hfr3, hst3⟩
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes 3 (startIdx + 3) regA3 (args[3]'(by omega)) st3
          hspAlign hspBound (by omega) hframeSmall hs3 (by simpa [Nat.add_assoc] using hpc3)
          (by simp [readReg, hregs3, hregs2, hregs1]; exact hsp0)
          (by simp [readReg, hregs3, hregs2, hregs1]; exact hargsRegs 3 (by omega)) with
        ⟨st4, hrun4, hpc4, hregs4, hr3, hpres3, hfr4, hst4⟩
      refine ⟨st4, runSteps_add _ _ 3 1 st0 st3 st4 (runSteps_add _ _ 2 1 st0 st2 st3 (runSteps_add _ _ 1 1 st0 st1 st2 hrun1 hrun2) hrun3) hrun4,
              by simpa [Nat.add_assoc] using hpc4, hregs4.trans (hregs3.trans (hregs2.trans hregs1)), ?_,
              framePreserved_trans hfr1 (framePreserved_trans hfr2 (framePreserved_trans hfr3 hfr4)), by omega⟩
      intro k hk
      match k, hk with
      | 0, _ => rw [hpres3 0 (by omega) (by omega), hpres2 0 (by omega) (by omega), hpres1 0 (by omega) (by omega)]; exact hr0
      | 1, _ => rw [hpres3 1 (by omega) (by omega), hpres2 1 (by omega) (by omega)]; exact hr1
      | 2, _ => rw [hpres3 2 (by omega) (by omega)]; exact hr2
      | 3, _ => exact hr3

private theorem exec_extraLocalZerosAux
    (prog : List Instr) (hwfProg : ∀ i ∈ prog, i.wf)
    (basePc : UInt32) (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (spFrame : UInt32) (frameBytes paramCount j k startIdx : Nat)
    (st0 : MachineState)
    (hspAlign : spFrame.toNat % 4 = 0)
    (hspBound : spFrame.toNat + frameBytes ≤ 4294967296)
    (hframeFits : (paramCount + j + k) * 4 ≤ frameBytes)
    (hframeSmall : frameBytes < 2048)
    (hslice : SliceAt prog (compileExtraLocalZerosAux paramCount j k) startIdx)
    (hpc0 : st0.pc = basePc + UInt32.ofNat (startIdx * 4))
    (hsp0 : readReg st0 regSp = spFrame) :
    ∃ st1,
      runSteps basePc (encodeProgram prog) k st0 = .ok st1 ∧
      st1.pc = basePc + UInt32.ofNat ((startIdx + k) * 4) ∧
      st1.regs = st0.regs ∧
      (∀ t, t < k → readWordLE st1.mem (spFrame + UInt32.ofNat ((paramCount + j + t) * 4)) = some 0) ∧
      (∀ idx, idx < paramCount + j →
        readWordLE st1.mem (spFrame + UInt32.ofNat (idx * 4)) =
        readWordLE st0.mem (spFrame + UInt32.ofNat (idx * 4))) ∧
      FramePreserved st0.mem st1.mem spFrame frameBytes ∧
      st1.steps = st0.steps + k := by
  induction k generalizing j startIdx st0 with
  | zero =>
      exact ⟨st0, rfl, by simpa using hpc0, rfl, fun t ht => by omega, fun _ _ => rfl,
             framePreserved_refl _ _ _, by omega⟩
  | succ k ih =>
      have hcons : compileExtraLocalZerosAux paramCount j (k + 1) =
          [.sw regSp regZero (UInt32.ofNat ((paramCount + j) * 4))] ++
          compileExtraLocalZerosAux paramCount (j + 1) k := rfl
      rw [hcons] at hslice
      have hs0 := sliceAt_left hslice
      have hsRest := sliceAt_right hslice
      rcases exec_store_slot prog hwfProg basePc hbaseAlign hbaseBound spFrame frameBytes
          (paramCount + j) startIdx regZero 0 st0 hspAlign hspBound (by omega) hframeSmall
          hs0 hpc0 hsp0 rfl with
        ⟨st1, hrun1, hpc1, hregs1, hr0, hpres0, hfr1, hst1⟩
      rcases ih (j + 1) (startIdx + 1) st1 (by omega) hsRest hpc1 (by simp [readReg, hregs1]; exact hsp0) with
        ⟨st2, hrun2, hpc2, hregs2, hrRest, hpresRest, hfr2, hst2⟩
      refine ⟨st2, by rw [Nat.add_comm]; exact runSteps_add _ _ 1 k st0 st1 st2 hrun1 hrun2, ?_, hregs2.trans hregs1, ?_, ?_,
              framePreserved_trans hfr1 hfr2, by omega⟩
      · rw [hpc2]; congr 2; omega
      · intro t ht
        cases t with
        | zero =>
            have h0 := hpresRest (paramCount + j) (by omega)
            rw [Nat.add_zero, h0]; exact hr0
        | succ t' =>
            have h1 := hrRest t' (by omega)
            have heq : paramCount + (j + 1) + t' = paramCount + j + (t' + 1) := by omega
            rwa [heq] at h1
      · intro idx hidx
        rw [hpresRest idx (by omega), hpres0 idx (by omega) (by omega)]

/--
  Full End-to-End Semantic Preservation Theorem for the Lean Reference RV32I Compiler:
  Executing the emitted raw `.text` machine-code bytes `compiled.codeBytes` directly on the
  RV32I operational semantics with ILP32 calling convention (`a0..a3 = args`, 16-byte aligned
  `sp`, return address `ra` outside `.text`):
  - terminates within `compiled.instrs.length` instructions (zero traps),
  - reaches `pc = ra`,
  - returns `a0 = MiniIR.evalModule m args`,
  - restores `sp = initSp`, `ra`, and all 12 callee-saved registers (`s0..s11`),
  - touches ONLY the bounded stack frame `[initSp - compiled.frameBytes, initSp)`.
-/
theorem rv32i_compiled_exec_correct
    (m : MiniIR.Module) (f : MiniIR.Function) (compiled : CompiledRv32iSpec)
    (args : List UInt32) (basePc initSp ra : UInt32) (st0 : MachineState)
    (hf : m.functions = [f])
    (hcomp : compileToRv32i m = some compiled)
    (hargsLen : args.length = f.paramCount)
    (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + compiled.codeBytes.length < 4294967296)
    (hspAlign : initSp.toNat % 16 = 0)
    (hspRoom : compiled.frameBytes ≤ initSp.toNat)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : ra.toNat < basePc.toNat ∨ basePc.toNat + compiled.codeBytes.length ≤ ra.toNat)
    (hpc0 : st0.pc = basePc)
    (hsp0 : readReg st0 regSp = initSp)
    (hra0 : readReg st0 regRa = ra)
    (hargsRegs : ∀ k (hk : k < f.paramCount), readReg st0 (10 + k) = args[k]'(by omega)) :
    ∃ res stFinal,
      MiniIR.evalModule m args = some res ∧
      runUntilPc basePc compiled.codeBytes ra (compiled.instrs.length + 1) st0 = .ok stFinal ∧
      stFinal.pc = ra ∧
      readReg stFinal regA0 = res ∧
      readReg stFinal regSp = initSp ∧
      readReg stFinal regRa = ra ∧
      (∀ r ∈ calleeSavedRegs, readReg stFinal r = readReg st0 r) ∧
      (∀ addr : UInt32,
        (addr.toNat < initSp.toNat - compiled.frameBytes ∨ initSp.toNat ≤ addr.toNat) →
        stFinal.mem addr = st0.mem addr) ∧
      stFinal.steps ≤ st0.steps + compiled.instrs.length := by
  have hsupp : SupportedRv32iModule m := (compileToRv32i_isSome_iff m).mp (by simp [hcomp])
  have hwfAll := (compileToRv32i_instrs_wf m compiled hcomp).1
  rcases evalModule_total m f args (supportedRv32i_implies_supportedMiniIR m hsupp) hf hargsLen with ⟨res, hevalMod⟩
  rcases compileToRv32i_eq_some hcomp with ⟨f', bi, hver, hfeat, hf', hsf, hce, rfl⟩
  rw [hf] at hf'; injection hf' with hfeq; subst hfeq
  dsimp only at hwfAll hbaseBound hspRoom hraOut ⊢
  rcases hsf with ⟨_, hp, hl, hres, hwfExpr, hnodes, hstack, _⟩
  simp only [maxParams, maxExtraLocals, maxStackDepth] at hp hl hstack
  let totalLocals := f.paramCount + f.localCount
  let fb := computeFrameBytes totalLocals (stackDepth f.body)
  let pro := compilePrologue f.paramCount f.localCount fb
  let epi := compileEpilogue fb
  let prog := pro ++ bi ++ epi
  have hfbDef : computeFrameBytes (f.paramCount + f.localCount) (stackDepth f.body) = fb := rfl
  have hproDef : compilePrologue f.paramCount f.localCount fb = pro := rfl
  have hepiDef : compileEpilogue fb = epi := rfl
  have hprogDef : pro ++ bi ++ epi = prog := rfl
  have hfbProps : fb % 16 = 0 ∧ (totalLocals + stackDepth f.body) * 4 ≤ fb ∧ fb ≤ 336 :=
    computeFrameBytes_props totalLocals (stackDepth f.body) (by omega) (by omega)
  have hcodeLen : (encodeProgram prog).length = prog.length * 4 := encodeProgram_length prog
  have hbaseBound' : basePc.toNat + (encodeProgram prog).length < 4294967296 := hbaseBound
  have hspRoom' : fb ≤ initSp.toNat := hspRoom
  have hbaseBoundProg : basePc.toNat + prog.length * 4 < 4294967296 := by omega
  -- Extract body evaluation from evalModule
  let initEnv := args ++ List.replicate f.localCount 0
  have hinitEnvLen : initEnv.length = totalLocals := by simp [initEnv, totalLocals, hargsLen]
  rcases evalExpr_total f.body initEnv (by simpa [ExprWellFormed, hinitEnvLen] using hwfExpr) with
    ⟨bodyRes, envFinal, hevalBody, _⟩
  have hresEq : bodyRes = res := by
    simp only [evalModule, hver, hfeat, hf, hres, hargsLen, bne_self_eq_false,
               Bool.false_eq_true, ↓reduceIte, initEnv, hevalBody, Option.map_some, Option.some.injEq] at hevalMod
    exact hevalMod
  subst hresEq
  -- Slice decompositions of prog
  have hsAll : SliceAt prog prog 0 := ⟨by omega, fun k hk => by simp⟩
  have hsPro : SliceAt prog pro 0 := sliceAt_left (sliceAt_left hsAll)
  have hsBody : SliceAt prog bi pro.length := sliceAt_congr (sliceAt_right (sliceAt_left hsAll)) (by omega)
  have hsEpi : SliceAt prog epi (pro.length + bi.length) := sliceAt_congr (sliceAt_right hsAll) (by simp)
  have hsAddiSp : SliceAt prog [.addi regSp regSp ((0 - UInt32.ofNat fb) &&& 0xFFF)] 0 :=
    sliceAt_left (sliceAt_left hsPro)
  have hsParams : SliceAt prog (compileParamStores f.paramCount) 1 :=
    sliceAt_congr (sliceAt_right (sliceAt_left hsPro)) (by simp)
  have hsZeros : SliceAt prog (compileExtraLocalZeros f.paramCount f.localCount) (1 + f.paramCount) :=
    sliceAt_congr (sliceAt_right hsPro) (by simp [compileParamStores_length f.paramCount hp]; omega)
  have hsEpi0 : SliceAt prog [.addi regSp regSp (UInt32.ofNat fb)] (pro.length + bi.length) :=
    sliceAt_left (a := [.addi regSp regSp (UInt32.ofNat fb)]) (b := [.jalr regZero regRa 0]) hsEpi
  have hsEpi1 : SliceAt prog [.jalr regZero regRa 0] (pro.length + bi.length + 1) :=
    sliceAt_right (a := [.addi regSp regSp (UInt32.ofNat fb)]) (b := [.jalr regZero regRa 0]) hsEpi
  -- 1. Execute prologue step 1: addi sp, sp, -fb
  rcases sliceAt_singleton hsAddiSp with ⟨h0lt, h0get⟩
  have hpc0' : st0.pc = basePc + UInt32.ofNat (0 * 4) := by simpa using hpc0
  have hstep0 := stepBytes_at_idx prog hwfAll basePc hbaseAlign hbaseBoundProg st0 0 _ h0lt h0get hpc0'
  let spFrame : UInt32 := UInt32.ofNat (initSp.toNat - fb)
  have hinitSpLt : initSp.toNat < 4294967296 := initSp.toBitVec.isLt
  have hspFrameNat : spFrame.toNat = initSp.toNat - fb := uint32_toNat_ofNat_small (by omega)
  have hsubSp : initSp + sext12 ((0 - UInt32.ofNat fb) &&& 0xFFF) = spFrame := by
    by_cases hfb0 : fb = 0
    · have hz : sext12 ((0 - UInt32.ofNat fb) &&& 0xFFF) = 0 := by rw [hfb0]; decide
      rw [hz, UInt32.add_zero]
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change initSp.toNat = spFrame.toNat
      rw [hspFrameNat]; omega
    · have hnegNat : (0 - UInt32.ofNat fb).toNat = 4294967296 - fb := by
        have h1 : (0 - UInt32.ofNat fb).toNat =
                  (4294967296 - (UInt32.ofNat fb).toNat + (0 : UInt32).toNat) % 4294967296 :=
          BitVec.toNat_sub (0 : BitVec 32) (UInt32.ofNat fb).toBitVec
        rw [h1, uint32_toNat_ofNat_small (by omega)]
        change (4294967296 - fb + 0) % 4294967296 = 4294967296 - fb
        rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      have hsextNeg : sext12 ((0 - UInt32.ofNat fb) &&& 0xFFF) = 0 - UInt32.ofNat fb :=
        sext12_of_ge_neg2048 _ (by omega)
      rw [hsextNeg]
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (initSp.toNat + (0 - UInt32.ofNat fb).toNat) % 4294967296 = spFrame.toNat
      rw [hspFrameNat, hnegNat]
      have : initSp.toNat + (4294967296 - fb) = (initSp.toNat - fb) + 4294967296 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let st1 : MachineState :=
    { st0 with regs := writeReg st0 regSp spFrame, pc := st0.pc + 4, steps := st0.steps + 1 }
  have hok0 : stepBytes basePc (encodeProgram prog) st0 = .ok st1 := by
    rw [hstep0]; simp only [stepInstr, hsp0, hsubSp, st1]
  have hpc1 : st1.pc = basePc + UInt32.ofNat (1 * 4) := by
    simp only [st1, hpc0']; exact pc_add_four basePc 0
  have hsp1 : readReg st1 regSp = spFrame := readReg_writeReg_same _ regSp _ (by decide)
  have hargs1 : ∀ k (hk : k < f.paramCount), readReg st1 (10 + k) = args[k]'(by omega) := by
    intro k hk
    have hne : 10 + k ≠ regSp := by simp [regSp]; omega
    rw [readReg_writeReg_ne _ regSp (10 + k) spFrame hne]
    exact hargsRegs k hk
  -- 2. Execute param stores
  rcases exec_paramStores prog hwfAll basePc hbaseAlign hbaseBoundProg spFrame fb f.paramCount 1
      args st1 (by omega) (by omega) hp (by omega) (by omega) hargsLen hargs1 hsParams hpc1 hsp1 with
    ⟨st2, hrun2, hpc2, hregs2, hparams2, hfr2, hst2⟩
  -- 3. Execute extra local zero stores
  rcases exec_extraLocalZerosAux prog hwfAll basePc hbaseAlign hbaseBoundProg spFrame fb f.paramCount
      0 f.localCount (1 + f.paramCount) st2 (by omega) (by omega) (by omega) (by omega)
      hsZeros hpc2 (by simp [readReg, hregs2]; exact hsp1) with
    ⟨st3, hrun3, hpc3, hregs3, hzeros3, hpres3, hfr3, hst3⟩
  -- Build LocalsMatch for initEnv
  have hloc3 : LocalsMatch st3.mem spFrame initEnv := by
    intro idx hidx
    simp only [initEnv, List.length_append, List.length_replicate, hargsLen] at hidx
    by_cases hlt : idx < f.paramCount
    · have hget : initEnv[idx]'(by simp [initEnv, hargsLen]; omega) = args[idx]'(by omega) := by
        simp only [initEnv]; rw [List.getElem_append_left (by omega)]
      rw [hget, hpres3 idx (by omega)]
      exact hparams2 idx hlt
    · have hget : initEnv[idx]'(by simp [initEnv, hargsLen]; omega) = 0 := by
        simp only [initEnv]; rw [List.getElem_append_right (by omega), List.getElem_replicate]
      rw [hget]
      have hz := hzeros3 (idx - f.paramCount) (by omega)
      have heq : f.paramCount + 0 + (idx - f.paramCount) = idx := by omega
      rwa [heq] at hz
  have hproLen : pro.length = 1 + f.paramCount + f.localCount := compilePrologue_length f.paramCount f.localCount fb hp
  have hpc3Pro : st3.pc = basePc + UInt32.ofNat (pro.length * 4) := by
    rw [hpc3]; congr 2; omega
  -- 4. Execute function body
  rcases exec_compileExpr prog hwfAll basePc hbaseAlign hbaseBoundProg spFrame fb totalLocals 0 pro.length
      (by omega) (by omega) (by omega) f.body bi initEnv envFinal bodyRes st3
      (by omega) hwfExpr hnodes hce hsBody hinitEnvLen hpc3Pro
      (by simp [readReg, hregs3, hregs2]; exact hsp1) hloc3 hevalBody with
    ⟨nBody, st4, hnBody, hrun4, hpc4, ha04, hregs4, _, _, hfr4, hst4⟩
  -- 5. Execute epilogue step 1: addi sp, sp, fb
  have hlenBi := compileExpr_length totalLocals 0 f.body bi hce
  have hpc4Epi : st4.pc = basePc + UInt32.ofNat ((pro.length + bi.length) * 4) := by
    rwa [hlenBi]
  rcases sliceAt_singleton hsEpi0 with ⟨he0lt, he0get⟩
  have hstepE0 := stepBytes_at_idx prog hwfAll basePc hbaseAlign hbaseBoundProg st4 _ _ he0lt he0get hpc4Epi
  have hfbNat : (UInt32.ofNat fb).toNat = fb := uint32_toNat_ofNat_small (by omega)
  have hsextFb : sext12 (UInt32.ofNat fb) = UInt32.ofNat fb :=
    sext12_of_lt_2048_direct _ (by omega)
  have hrestoreSp : spFrame + sext12 (UInt32.ofNat fb) = initSp := by
    rw [hsextFb]
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (spFrame + UInt32.ofNat fb).toNat = initSp.toNat
    rw [uint32_add_toNat_no_wrap (by omega), hspFrameNat, hfbNat]
    omega
  have hsp4 : readReg st4 regSp = spFrame := by
    rw [hregs4.1]; simp [readReg, hregs3, hregs2]; exact hsp1
  let st5 : MachineState :=
    { st4 with regs := writeReg st4 regSp initSp, pc := st4.pc + 4, steps := st4.steps + 1 }
  have hokE0 : stepBytes basePc (encodeProgram prog) st4 = .ok st5 := by
    rw [hstepE0]; simp only [stepInstr, hsp4, hrestoreSp, st5]
  have hpc5 : st5.pc = basePc + UInt32.ofNat ((pro.length + bi.length + 1) * 4) := by
    simp only [st5, hpc4Epi]; exact pc_add_four basePc (pro.length + bi.length)
  -- 6. Execute epilogue step 2: jalr zero, ra, 0
  rcases sliceAt_singleton hsEpi1 with ⟨he1lt, he1get⟩
  have hstepE1 := stepBytes_at_idx prog hwfAll basePc hbaseAlign hbaseBoundProg st5 _ _ he1lt he1get hpc5
  have hra1 : readReg st1 regRa = ra := by
    rw [readReg_writeReg_ne _ regSp regRa spFrame (by decide)]; exact hra0
  have hra4 : readReg st4 regRa = ra := by
    rw [hregs4.2.1]; simp [readReg, hregs3, hregs2]; exact hra1
  have hra5 : readReg st5 regRa = ra := by
    rw [readReg_writeReg_ne _ regSp regRa initSp (by decide)]; exact hra4
  have htargetRa : (readReg st5 regRa + sext12 0) &&& 0xFFFFFFFE = ra := by
    rw [hra5, show sext12 0 = 0 from by decide, UInt32.add_zero]
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq
    intro i
    change (ra.toNat &&& (0xFFFFFFFE : UInt32).toNat).testBit i = ra.toNat.testBit i
    rw [Nat.testBit_and]
    by_cases h0 : i = 0
    · subst h0; rw [Nat.testBit_zero]; simp [show ra.toNat % 2 = 0 by omega]
    · by_cases hi : i < 32
      · have hm : (0xFFFFFFFE : UInt32).toNat.testBit i = true := by
          have hval : (0xFFFFFFFE : UInt32).toNat = (2 ^ 31 - 1) <<< 1 := rfl
          rw [hval, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
          simp [show 1 ≤ i by omega, show i - 1 < 31 by omega]
        rw [hm, Bool.and_true]
      · have hltR : ra.toNat < 4294967296 := ra.toBitVec.isLt
        have hr0 : ra.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltR (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
        simp [hr0]
  let st6 : MachineState :=
    { st5 with regs := writeReg st5 regZero (st5.pc + 4), pc := ra, steps := st5.steps + 1 }
  have hokE1 : stepBytes basePc (encodeProgram prog) st5 = .ok st6 := by
    rw [hstepE1]; simp only [stepInstr, htargetRa, hraAlign, beq_self_eq_true, ↓reduceIte, st6]
  -- Combine all steps
  let totalSteps := 1 + f.paramCount + f.localCount + nBody + 1 + 1
  have hrunTotal : runSteps basePc (encodeProgram prog) totalSteps st0 = .ok st6 :=
    runSteps_add _ _ (1 + f.paramCount + f.localCount + nBody + 1) 1 st0 st5 st6
      (runSteps_add _ _ (1 + f.paramCount + f.localCount + nBody) 1 st0 st4 st5
        (runSteps_add _ _ (1 + f.paramCount + f.localCount) nBody st0 st3 st4
          (runSteps_add _ _ (1 + f.paramCount) f.localCount st0 st2 st3
            (runSteps_add _ _ 1 f.paramCount st0 st1 st2
              (runSteps_one _ _ _ _ hok0) hrun2)
            hrun3)
          hrun4)
        (runSteps_one _ _ _ _ hokE0))
      (runSteps_one _ _ _ _ hokE1)
  have hepiLen : epi.length = 2 := compileEpilogue_length fb
  have hprogLen : prog.length = pro.length + bi.length + epi.length := by
    simp only [prog, List.length_append]
  have hstepsBound : totalSteps ≤ prog.length := by omega
  have huntil := runUntilPc_of_runSteps basePc (encodeProgram prog) ra totalSteps (prog.length + 1)
      st0 st6 hraOut hrunTotal rfl (by omega)
  have hwr0 : writeReg st5 regZero (st5.pc + 4) = st5.regs := rfl
  refine ⟨bodyRes, st6, hevalMod, huntil, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- a0 = bodyRes
    have : readReg st5 regA0 = bodyRes := by
      rw [readReg_writeReg_ne _ regSp regA0 initSp (by decide)]; exact ha04
    simpa [st6, readReg, hwr0] using this
  · -- sp = initSp
    have : readReg st5 regSp = initSp := readReg_writeReg_same _ regSp _ (by decide)
    simpa [st6, readReg, hwr0] using this
  · -- ra = ra
    simpa [st6, readReg, hwr0] using hra5
  · -- callee-saved registers s0..s11 preserved
    intro r hr
    have hneSp : r ≠ regSp := calleeSaved_ne r regSp hr (by decide)
    have hr1 : readReg st1 r = readReg st0 r := readReg_writeReg_ne _ regSp r spFrame hneSp
    have hr4 : readReg st4 r = readReg st0 r := by
      rw [hregs4.2.2 r hr]; simp only [readReg, hregs3, hregs2]; exact hr1
    have hr5 : readReg st5 r = readReg st0 r := by
      rw [readReg_writeReg_ne _ regSp r initSp hneSp]; exact hr4
    simpa [st6, readReg, hwr0] using hr5
  · -- memory outside [initSp - fb, initSp) completely untouched
    intro addr haddr
    have hfrAll : FramePreserved st0.mem st4.mem spFrame fb :=
      framePreserved_trans (framePreserved_refl _ _ _)
        (framePreserved_trans hfr2 (framePreserved_trans hfr3 hfr4))
    have haddr' : addr.toNat < initSp.toNat - fb ∨ initSp.toNat ≤ addr.toNat := haddr
    have haddrSp : addr.toNat < spFrame.toNat ∨ spFrame.toNat + fb ≤ addr.toNat := by omega
    exact hfrAll addr haddrSp
  · -- bounded instruction count
    change st6.steps ≤ st0.steps + prog.length
    simp only [st6, st5, st1] at hst4 hst3 hst2 ⊢
    omega

/-! ### Part 6: Unified Von Neumann Memory Execution & Code/Stack Disjointness -/

private theorem uint32_eq_base_add_nat (basePc pc : UInt32) (k : Nat)
    (hsum : basePc.toNat + k < 4294967296) (heq : pc.toNat = basePc.toNat + k) :
    pc = basePc + UInt32.ofNat k := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change pc.toNat = (basePc + UInt32.ofNat k).toNat
  rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
      uint32_toNat_ofNat_small (by omega), heq]

private theorem readWordLE_eq_fetchWordAt
    (mem : Memory) (basePc pc : UInt32) (code : List UInt8)
    (hload : CodeLoaded mem basePc code)
    (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + code.length < 4294967296)
    (hpcAlign : pc.toNat % 4 = 0)
    (hpcGe : basePc.toNat ≤ pc.toNat)
    (hpcLt : pc.toNat - basePc.toNat + 4 ≤ code.length) :
    readWordLE mem pc = fetchWordAt code (pc.toNat - basePc.toNat) := by
  let off := pc.toNat - basePc.toNat
  change readWordLE mem pc = fetchWordAt code off
  have hoffMod : off % 4 = 0 := by omega
  have hpcLt32 : pc.toNat < 4294967296 := pc.toBitVec.isLt
  have ha0 : pc = basePc + UInt32.ofNat off :=
    uint32_eq_base_add_nat basePc pc off (by omega) (by omega)
  have ha1 : pc + 1 = basePc + UInt32.ofNat (off + 1) :=
    uint32_eq_base_add_nat basePc (pc + 1) (off + 1) (by omega)
      (by rw [uint32_add_toNat_no_wrap (by change pc.toNat + 1 < 4294967296; omega)]; change pc.toNat + 1 = _; omega)
  have ha2 : pc + 2 = basePc + UInt32.ofNat (off + 2) :=
    uint32_eq_base_add_nat basePc (pc + 2) (off + 2) (by omega)
      (by rw [uint32_add_toNat_no_wrap (by change pc.toNat + 2 < 4294967296; omega)]; change pc.toNat + 2 = _; omega)
  have ha3 : pc + 3 = basePc + UInt32.ofNat (off + 3) :=
    uint32_eq_base_add_nat basePc (pc + 3) (off + 3) (by omega)
      (by rw [uint32_add_toNat_no_wrap (by change pc.toNat + 3 < 4294967296; omega)]; change pc.toNat + 3 = _; omega)
  have hm0 : mem pc = code[off]'(by omega) := (congrArg mem ha0).trans (hload off (by omega))
  have hm1 : mem (pc + 1) = code[off + 1]'(by omega) := (congrArg mem ha1).trans (hload (off + 1) (by omega))
  have hm2 : mem (pc + 2) = code[off + 2]'(by omega) := (congrArg mem ha2).trans (hload (off + 2) (by omega))
  have hm3 : mem (pc + 3) = code[off + 3]'(by omega) := (congrArg mem ha3).trans (hload (off + 3) (by omega))
  unfold readWordLE fetchWordAt
  simp only [hpcAlign, hoffMod, beq_self_eq_true, ↓reduceIte,
             List.getElem?_eq_getElem (show off < code.length by omega),
             List.getElem?_eq_getElem (show off + 1 < code.length by omega),
             List.getElem?_eq_getElem (show off + 2 < code.length by omega),
             List.getElem?_eq_getElem (show off + 3 < code.length by omega)]
  exact congrArg some (congr (congr (congr (congrArg bytes4ToWordLE hm0) hm1) hm2) hm3)

private theorem stepUnified_eq_stepBytes
    (basePc : UInt32) (code : List UInt8) (st : MachineState)
    (hload : CodeLoaded st.mem basePc code)
    (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + code.length < 4294967296)
    (hpcAlign : st.pc.toNat % 4 = 0)
    (hpcGe : basePc.toNat ≤ st.pc.toNat)
    (hpcLt : st.pc.toNat - basePc.toNat + 4 ≤ code.length) :
    stepUnified st = stepBytes basePc code st := by
  have hge : ¬(st.pc.toNat < basePc.toNat) := by omega
  have hbound : ¬(st.pc.toNat - basePc.toNat + 4 > code.length) := by omega
  unfold stepUnified stepBytes
  simp only [hpcAlign, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hge, hbound]
  rw [readWordLE_eq_fetchWordAt st.mem basePc st.pc code hload hbaseAlign hbaseBound hpcAlign hpcGe hpcLt]

private theorem codeLoaded_of_framePreserved
    (m0 m1 : Memory) (basePc spFrame : UInt32) (code : List UInt8) (fb : Nat)
    (hload : CodeLoaded m0 basePc code)
    (hbaseBound : basePc.toNat + code.length < 4294967296)
    (hdisj : spFrame.toNat + fb ≤ basePc.toNat ∨ basePc.toNat + code.length ≤ spFrame.toNat)
    (hpres : FramePreserved m0 m1 spFrame fb) :
    CodeLoaded m1 basePc code := by
  intro i hi
  have haddrNat : (basePc + UInt32.ofNat i).toNat = basePc.toNat + i := by
    rw [uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
        uint32_toNat_ofNat_small (by omega)]
  rw [hpres (basePc + UInt32.ofNat i) (by omega)]
  exact hload i hi

/-- Syntactic safety property on every instruction in `[1, bodyEnd)` (between prologue `addi sp` and epilogue):
    never modifies `sp` or `ra`, every `sw` targets `[sp, sp + fb)`, and every branch/jump stays within `[1, bodyEnd]`. -/
private def SafeBodyInstr (fb bodyEnd idx : Nat) : Instr → Prop
  | .sw rs1 _ imm => rs1 = regSp ∧ (sext12 imm).toNat + 4 ≤ fb
  | .beq _ _ imm =>
      (sext13 imm).toNat % 4 = 0 ∧ 4 ≤ (sext13 imm).toNat ∧ idx + (sext13 imm).toNat / 4 ≤ bodyEnd
  | .jal rd imm =>
      rd ≠ regSp ∧ rd ≠ regRa ∧
      (sext21 imm).toNat % 4 = 0 ∧ 4 ≤ (sext21 imm).toNat ∧ idx + (sext21 imm).toNat / 4 ≤ bodyEnd
  | .jalr _ _ _ | .bne _ _ _ | .blt _ _ _ | .bge _ _ _ | .bltu _ _ _ | .bgeu _ _ _
  | .slli _ _ _ | .srli _ _ _ | .srai _ _ _
  | .lb _ _ _ | .lh _ _ _ | .lbu _ _ _ | .lhu _ _ _
  | .sb _ _ _ | .sh _ _ _ => False
  | .add rd _ _ | .sub rd _ _ | .sll rd _ _ | .slt rd _ _ | .sltu rd _ _
  | .xor rd _ _ | .srl rd _ _ | .sra rd _ _ | .or rd _ _ | .and rd _ _
  | .addi rd _ _ | .slti rd _ _ | .sltiu rd _ _ | .xori rd _ _ | .ori rd _ _ | .andi rd _ _
  | .lw rd _ _ | .lui rd _ | .auipc rd _ => rd ≠ regSp ∧ rd ≠ regRa

private theorem getElem?_append_cases {α : Type} {xs ys : List α} {k : Nat} {x : α}
    (h : (xs ++ ys)[k]? = some x) :
    (k < xs.length ∧ xs[k]? = some x) ∨ (xs.length ≤ k ∧ ys[k - xs.length]? = some x) := by
  by_cases hlt : k < xs.length
  · left; rw [List.getElem?_append_left hlt] at h; exact ⟨hlt, h⟩
  · right; rw [List.getElem?_append_right (by omega)] at h; exact ⟨by omega, h⟩

private theorem compileConstA0_safe (v : UInt32) (fb bodyEnd idx : Nat) :
    ∀ x ∈ compileConstA0 v, SafeBodyInstr fb bodyEnd idx x := by
  unfold compileConstA0
  split
  · intro x hx; simp at hx; subst hx; exact ⟨by decide, by decide⟩
  · split
    · intro x hx; simp at hx; subst hx; exact ⟨by decide, by decide⟩
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem compileBinOpT0A0_safe (op : BinOp) (oi : List Instr)
    (h : compileBinOpT0A0 op = some oi) (fb bodyEnd idx : Nat) :
    ∀ x ∈ oi, SafeBodyInstr fb bodyEnd idx x := by
  cases op with
  | divS => simp [compileBinOpT0A0] at h
  | add | sub | and | or | xor | shl | shrU | ltU | gtU =>
      simp only [compileBinOpT0A0, Option.some.injEq] at h; subst h
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨by decide, by decide⟩
  | eq | ne | leU | geU =>
      simp only [compileBinOpT0A0, Option.some.injEq] at h; subst h
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem compileExpr_safe
    (totalLocals d startIdx bodyEnd fb : Nat) (e : Expr) (ins : List Instr)
    (htl : totalLocals ≤ 20)
    (hst : d + stackDepth e ≤ 64)
    (hfb : (totalLocals + d + stackDepth e) * 4 ≤ fb)
    (hnodes : nodeCount e ≤ rv32iMaxExprNodes)
    (hwf : ExprWellFormed totalLocals e)
    (hce : compileExpr totalLocals d e = some ins)
    (hend : startIdx + ins.length ≤ bodyEnd) :
    ∀ k x, ins[k]? = some x → SafeBodyInstr fb bodyEnd (startIdx + k) x := by
  induction e generalizing d startIdx ins with
  | const v =>
      simp only [compileExpr, Option.some.injEq] at hce; subst hce
      intro k x hx
      exact compileConstA0_safe v fb bodyEnd (startIdx + k) x (List.mem_of_getElem? hx)
  | localGet idx =>
      simp only [compileExpr, Option.some.injEq] at hce; subst hce
      intro k x hx
      have hmem := List.mem_of_getElem? hx
      simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨by decide, by decide⟩
  | localLet idx val body ihv ihb =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true, decide_eq_true_eq] at hwf
      rcases hwf with ⟨⟨hidx, hwfV⟩, hwfB⟩
      simp only [stackDepth, nodeCount] at hst hfb hnodes
      simp only [compileExpr, Option.bind_eq_bind] at hce
      cases h1 : compileExpr totalLocals d val with
      | none => simp [h1] at hce
      | some vi =>
          simp only [h1, Option.bind_some] at hce
          cases h2 : compileExpr totalLocals d body with
          | none => simp [h2] at hce
          | some bi =>
              simp only [h2, Option.bind_some, Option.some.injEq] at hce; subst hce
              simp only [List.length_append, List.length_singleton] at hend
              intro k x hx
              rcases getElem?_append_cases hx with ⟨hkv, hget⟩ | ⟨hge, hget⟩
              · rcases getElem?_append_cases hget with ⟨hk1, hget1⟩ | ⟨hge1, hget1⟩
                · exact ihv d startIdx vi (by omega) (by omega) (by omega) hwfV h1 (by omega) k x hget1
                · have hmem := List.mem_of_getElem? hget1
                  simp only [List.mem_singleton] at hmem; subst hmem
                  refine ⟨rfl, ?_⟩
                  have hlt : (UInt32.ofNat (idx * 4)).toNat = idx * 4 := uint32_toNat_ofNat_small (by omega)
                  rw [sext12_of_lt_2048_direct _ (by omega), hlt]; omega
              · simp only [List.length_append, List.length_singleton] at hge hget
                have hidxEq : startIdx + k = (startIdx + vi.length + 1) + (k - (vi.length + 1)) := by omega
                rw [hidxEq]
                exact ihb d (startIdx + vi.length + 1) bi (by omega) (by omega) (by omega) hwfB h2 (by omega) _ x hget
  | binary op l r ihl ihr =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hop, hwfL⟩, hwfR⟩
      simp only [stackDepth, nodeCount] at hst hfb hnodes
      simp only [compileExpr, Option.bind_eq_bind] at hce
      cases h1 : compileExpr totalLocals d l with
      | none => simp [h1] at hce
      | some li =>
          simp only [h1, Option.bind_some] at hce
          cases h2 : compileExpr totalLocals (d + 1) r with
          | none => simp [h2] at hce
          | some ri =>
              simp only [h2, Option.bind_some] at hce
              cases h3 : compileBinOpT0A0 op with
              | none => simp [h3] at hce
              | some oi =>
                  simp only [h3, Option.bind_some, Option.some.injEq] at hce; subst hce
                  simp only [List.length_append, List.length_singleton] at hend
                  intro k x hx
                  rcases getElem?_append_cases hx with ⟨_, h1234⟩ | ⟨_, ho⟩
                  · rcases getElem?_append_cases h1234 with ⟨_, h123⟩ | ⟨_, hlw⟩
                    · rcases getElem?_append_cases h123 with ⟨_, h12⟩ | ⟨hgeR, hr⟩
                      · rcases getElem?_append_cases h12 with ⟨_, hl⟩ | ⟨_, hsw⟩
                        · exact ihl d startIdx li (by omega) (by omega) (by omega) hwfL h1 (by omega) k x hl
                        · have hmem := List.mem_of_getElem? hsw
                          simp only [List.mem_singleton] at hmem; subst hmem
                          refine ⟨rfl, ?_⟩
                          have hlt : (UInt32.ofNat ((totalLocals + d) * 4)).toNat = (totalLocals + d) * 4 :=
                            uint32_toNat_ofNat_small (by omega)
                          rw [sext12_of_lt_2048_direct _ (by omega), hlt]; omega
                      · simp only [List.length_append, List.length_singleton] at hgeR hr
                        have hidxEq : startIdx + k = (startIdx + li.length + 1) + (k - (li.length + 1)) := by omega
                        rw [hidxEq]
                        exact ihr (d + 1) (startIdx + li.length + 1) ri (by omega) (by omega) (by omega) hwfR h2 (by omega) _ x hr
                    · have hmem := List.mem_of_getElem? hlw
                      simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨by decide, by decide⟩
                  · exact compileBinOpT0A0_safe op oi h3 fb bodyEnd (startIdx + k) x (List.mem_of_getElem? ho)
  | ifElse c t e ihc iht ihe =>
      simp only [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hwfC, hwfT⟩, hwfE⟩
      simp only [stackDepth, nodeCount] at hst hfb hnodes
      simp only [compileExpr, Option.bind_eq_bind] at hce
      cases h1 : compileExpr totalLocals d c with
      | none => simp [h1] at hce
      | some ci =>
          simp only [h1, Option.bind_some] at hce
          cases h2 : compileExpr totalLocals d t with
          | none => simp [h2] at hce
          | some ti =>
              simp only [h2, Option.bind_some] at hce
              cases h3 : compileExpr totalLocals d e with
              | none => simp [h3] at hce
              | some ei =>
                  simp only [h3, Option.bind_some, Option.some.injEq] at hce; subst hce
                  have hlenT := compileExpr_length totalLocals d t ti h2
                  have hlenE := compileExpr_length totalLocals d e ei h3
                  have hbt := exprInstrCount_bound t
                  have hbe := exprInstrCount_bound e
                  unfold rv32iMaxExprNodes at hnodes
                  simp only [List.length_append, List.length_singleton] at hend
                  intro k x hx
                  rcases getElem?_append_cases hx with ⟨_, h1234⟩ | ⟨hgeE, he⟩
                  · rcases getElem?_append_cases h1234 with ⟨_, h123⟩ | ⟨hgeJ, hjal⟩
                    · rcases getElem?_append_cases h123 with ⟨_, h12⟩ | ⟨hgeT, ht⟩
                      · rcases getElem?_append_cases h12 with ⟨_, hc⟩ | ⟨hgeB, hbeq⟩
                        · exact ihc d startIdx ci (by omega) (by omega) (by unfold rv32iMaxExprNodes; omega) hwfC h1 (by omega) k x hc
                        · have hmem := List.mem_of_getElem? hbeq
                          simp only [List.mem_singleton] at hmem; subst hmem
                          have hkEq : k = ci.length := by
                            cases hk0 : k - ci.length with
                            | zero => omega
                            | succ _ => rw [hk0] at hbeq; simp at hbeq
                          subst hkEq
                          have hvalLt : (UInt32.ofNat ((exprInstrCount t + 2) * 4)).toNat = (exprInstrCount t + 2) * 4 :=
                            uint32_toNat_ofNat_small (by omega)
                          have hsext : (sext13 (UInt32.ofNat ((exprInstrCount t + 2) * 4))).toNat =
                                       (exprInstrCount t + 2) * 4 := by
                            rw [sext13_of_lt_4096 _ (by omega), hvalLt]
                          unfold SafeBodyInstr; dsimp only; rw [hsext]; omega
                      · simp only [List.length_append, List.length_singleton] at hgeT ht
                        have hidxEq : startIdx + k = (startIdx + ci.length + 1) + (k - (ci.length + 1)) := by omega
                        rw [hidxEq]
                        exact iht d (startIdx + ci.length + 1) ti (by omega) (by omega)
                          (by unfold rv32iMaxExprNodes; omega) hwfT h2 (by omega) _ x ht
                    · simp only [List.length_append, List.length_singleton] at hgeJ hjal
                      have hmem := List.mem_of_getElem? hjal
                      simp only [List.mem_singleton] at hmem; subst hmem
                      have hkEq : k = ci.length + 1 + ti.length := by
                        cases hk0 : k - (ci.length + 1 + ti.length) with
                        | zero => omega
                        | succ _ => rw [hk0] at hjal; simp at hjal
                      subst hkEq
                      have hvalLt : (UInt32.ofNat ((exprInstrCount e + 1) * 4)).toNat = (exprInstrCount e + 1) * 4 :=
                        uint32_toNat_ofNat_small (by omega)
                      have hsext : (sext21 (UInt32.ofNat ((exprInstrCount e + 1) * 4))).toNat =
                                   (exprInstrCount e + 1) * 4 := by
                        rw [sext21_of_lt_1048576 _ (by omega), hvalLt]
                      unfold SafeBodyInstr; dsimp only; rw [hsext]; exact ⟨by decide, by decide, by omega, by omega, by omega⟩
                  · simp only [List.length_append, List.length_singleton] at hgeE he
                    have hidxEq : startIdx + k =
                        (startIdx + ci.length + 1 + ti.length + 1) + (k - (ci.length + 1 + ti.length + 1)) := by omega
                    rw [hidxEq]
                    exact ihe d (startIdx + ci.length + 1 + ti.length + 1) ei (by omega) (by omega)
                      (by unfold rv32iMaxExprNodes; omega) hwfE h3 (by omega) _ x he
  | unsupported _ => simp [ExprWellFormed, exprWellFormedB] at hwf

private theorem stepInstr_safe_preserves
    (instr : Instr) (basePc spFrame ra : UInt32) (code : List UInt8)
    (fb bodyEnd idx : Nat) (st st' : MachineState)
    (hsafe : SafeBodyInstr fb bodyEnd idx instr)
    (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + code.length < 4294967296)
    (hcodeLen : bodyEnd * 4 ≤ code.length)
    (hspAlign : spFrame.toNat % 4 = 0)
    (hspBound : spFrame.toNat + fb < 4294967296)
    (hdisj : spFrame.toNat + fb ≤ basePc.toNat ∨ basePc.toNat + code.length ≤ spFrame.toNat)
    (hidxLo : 1 ≤ idx) (hidxHi : idx < bodyEnd)
    (hpc : st.pc = basePc + UInt32.ofNat (idx * 4))
    (hsp : readReg st regSp = spFrame)
    (hra : readReg st regRa = ra)
    (hload : CodeLoaded st.mem basePc code)
    (hstep : stepInstr st instr = .ok st') :
    readReg st' regSp = spFrame ∧
    readReg st' regRa = ra ∧
    CodeLoaded st'.mem basePc code ∧
    ∃ idx', 1 ≤ idx' ∧ idx' ≤ bodyEnd ∧ st'.pc = basePc + UInt32.ofNat (idx' * 4) := by
  have hpcPlus4 : st.pc + 4 = basePc + UInt32.ofNat ((idx + 1) * 4) := by
    rw [hpc]; exact pc_add_four basePc idx
  cases instr with
  | sw rs1 rs2 imm =>
      rcases hsafe with ⟨rfl, hoffLe⟩
      unfold stepInstr at hstep
      dsimp only at hstep
      rw [hsp] at hstep
      cases hw : writeWordLE st.mem (spFrame + sext12 imm) (readReg st rs2) with
      | none => simp [hw] at hstep
      | some m' =>
          simp only [hw, ExecOutcome.ok.injEq] at hstep
          subst hstep
          have halignAddr : (spFrame + sext12 imm).toNat % 4 = 0 := by
            unfold writeWordLE at hw
            split at hw
            · rename_i ha; simpa using ha
            · simp at hw
          have haddrNat : (spFrame + sext12 imm).toNat = spFrame.toNat + (sext12 imm).toNat :=
            uint32_add_toNat_no_wrap (by omega)
          have hfp : FramePreserved st.mem m' spFrame fb := by
            intro a ha
            exact writeWordLE_preserves_byte st.mem m' (spFrame + sext12 imm) (readReg st rs2) a
              halignAddr hw (by omega)
          exact ⟨hsp, hra, codeLoaded_of_framePreserved st.mem m' basePc spFrame code fb hload hbaseBound hdisj hfp,
                 idx + 1, by omega, by omega, hpcPlus4⟩
  | beq rs1 rs2 imm =>
      rcases hsafe with ⟨hmod, hge4, hleEnd⟩
      unfold stepInstr at hstep; dsimp only at hstep
      by_cases hcond : (readReg st rs1 == readReg st rs2) = true
      · simp only [hcond, ↓reduceIte] at hstep
        split at hstep
        · simp only [ExecOutcome.ok.injEq] at hstep; subst hstep
          refine ⟨hsp, hra, hload, idx + (sext13 imm).toNat / 4, by omega, hleEnd, ?_⟩
          apply uint32_eq_base_add_nat basePc (st.pc + sext13 imm) ((idx + (sext13 imm).toNat / 4) * 4) (by omega)
          have hpcNat : st.pc.toNat = basePc.toNat + idx * 4 := by
            rw [hpc, uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
                uint32_toNat_ofNat_small (by omega)]
          rw [uint32_add_toNat_no_wrap (by omega)]; omega
        · simp at hstep
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
        split at hstep
        · simp only [ExecOutcome.ok.injEq] at hstep; subst hstep
          exact ⟨hsp, hra, hload, idx + 1, by omega, by omega, hpcPlus4⟩
        · simp at hstep
  | jal rd imm =>
      rcases hsafe with ⟨hneSp, hneRa, hmod, hge4, hleEnd⟩
      unfold stepInstr at hstep; dsimp only at hstep
      split at hstep
      · simp only [ExecOutcome.ok.injEq] at hstep; subst hstep
        refine ⟨by rw [readReg_writeReg_ne _ rd regSp _ hneSp.symm]; exact hsp,
                by rw [readReg_writeReg_ne _ rd regRa _ hneRa.symm]; exact hra,
                hload, idx + (sext21 imm).toNat / 4, by omega, hleEnd, ?_⟩
        apply uint32_eq_base_add_nat basePc (st.pc + sext21 imm) ((idx + (sext21 imm).toNat / 4) * 4) (by omega)
        have hpcNat : st.pc.toNat = basePc.toNat + idx * 4 := by
          rw [hpc, uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
              uint32_toNat_ofNat_small (by omega)]
        rw [uint32_add_toNat_no_wrap (by omega)]; omega
      · simp at hstep
  | lw rd rs1 imm =>
      rcases hsafe with ⟨hneSp, hneRa⟩
      unfold stepInstr at hstep; dsimp only at hstep
      cases hr : readWordLE st.mem (readReg st rs1 + sext12 imm) with
      | none => simp [hr] at hstep
      | some v =>
          simp only [hr, ExecOutcome.ok.injEq] at hstep; subst hstep
          exact ⟨by rw [readReg_writeReg_ne _ rd regSp _ hneSp.symm]; exact hsp,
                 by rw [readReg_writeReg_ne _ rd regRa _ hneRa.symm]; exact hra,
                 hload, idx + 1, by omega, by omega, hpcPlus4⟩
  | jalr _ _ _ | bne _ _ _ | blt _ _ _ | bge _ _ _ | bltu _ _ _ | bgeu _ _ _
  | slli _ _ _ | srli _ _ _ | srai _ _ _
  | lb _ _ _ | lh _ _ _ | lbu _ _ _ | lhu _ _ _
  | sb _ _ _ | sh _ _ _ =>
      exact False.elim hsafe
  | add rd _ _ | sub rd _ _ | sll rd _ _ | slt rd _ _ | sltu rd _ _
  | xor rd _ _ | srl rd _ _ | sra rd _ _ | or rd _ _ | and rd _ _
  | addi rd _ _ | slti rd _ _ | sltiu rd _ _ | xori rd _ _ | ori rd _ _ | andi rd _ _
  | lui rd _ | auipc rd _ =>
      rcases hsafe with ⟨hneSp, hneRa⟩
      unfold stepInstr at hstep; dsimp only at hstep
      injection hstep with hst; subst hst
      exact ⟨by rw [readReg_writeReg_ne _ rd regSp _ hneSp.symm]; exact hsp,
             by rw [readReg_writeReg_ne _ rd regRa _ hneRa.symm]; exact hra,
             hload, idx + 1, by omega, by omega, hpcPlus4⟩

private theorem compileParamStores_safe (p totalLocals fb bodyEnd idx : Nat)
    (hp : p ≤ 4) (hfb : totalLocals * 4 ≤ fb) (hpLe : p ≤ totalLocals) :
    ∀ x ∈ compileParamStores p, SafeBodyInstr fb bodyEnd idx x := by
  unfold compileParamStores
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with ((h1 | h2) | h3) | h4
  · split at h1 <;> simp at h1; subst h1
    refine ⟨rfl, ?_⟩; rw [show sext12 0 = 0 from by decide]; change 0 + 4 ≤ fb; omega
  · split at h2 <;> simp at h2; subst h2
    refine ⟨rfl, ?_⟩; rw [show sext12 4 = 4 from by decide]; change 4 + 4 ≤ fb; omega
  · split at h3 <;> simp at h3; subst h3
    refine ⟨rfl, ?_⟩; rw [show sext12 8 = 8 from by decide]; change 8 + 4 ≤ fb; omega
  · split at h4 <;> simp at h4; subst h4
    refine ⟨rfl, ?_⟩; rw [show sext12 12 = 12 from by decide]; change 12 + 4 ≤ fb; omega

private theorem compileExtraLocalZerosAux_safe (p j k fb bodyEnd idx : Nat)
    (hp : p ≤ 4) (hjk : j + k ≤ 16) (hfb : (p + j + k) * 4 ≤ fb) :
    ∀ x ∈ compileExtraLocalZerosAux p j k, SafeBodyInstr fb bodyEnd idx x := by
  induction k generalizing j with
  | zero => intro x hx; simp [compileExtraLocalZerosAux] at hx
  | succ k ih =>
      intro x hx
      simp only [compileExtraLocalZerosAux, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · refine ⟨rfl, ?_⟩
        have hlt : (UInt32.ofNat ((p + j) * 4)).toNat = (p + j) * 4 := uint32_toNat_ofNat_small (by omega)
        rw [sext12_of_lt_2048_direct _ (by omega), hlt]; omega
      · exact ih (j + 1) (by omega) (by omega) x hrest

private theorem runUntilPcUnified_body
    (prog : List Instr) (basePc spFrame ra : UInt32) (fb bodyEnd : Nat)
    (hwf : ∀ i ∈ prog, i.wf)
    (hlenProg : prog.length = bodyEnd + 2)
    (hsafeBody : ∀ k x, 1 ≤ k → k < bodyEnd → prog[k]? = some x → SafeBodyInstr fb bodyEnd k x)
    (hepi0 : prog[bodyEnd]? = some (.addi regSp regSp (UInt32.ofNat fb)))
    (hepi1 : prog[bodyEnd + 1]? = some (.jalr regZero regRa 0))
    (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + prog.length * 4 < 4294967296)
    (hspAlign : spFrame.toNat % 4 = 0)
    (hspBound : spFrame.toNat + fb < 4294967296)
    (hdisj : spFrame.toNat + fb ≤ basePc.toNat ∨ basePc.toNat + prog.length * 4 ≤ spFrame.toNat)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : ra.toNat < basePc.toNat ∨ basePc.toNat + prog.length * 4 ≤ ra.toNat)
    (fuel : Nat) (st stF : MachineState) (idx : Nat)
    (hidxLo : 1 ≤ idx) (hidxHi : idx ≤ bodyEnd + 1)
    (hpc : st.pc = basePc + UInt32.ofNat (idx * 4))
    (hsp : idx < bodyEnd → readReg st regSp = spFrame)
    (hra : readReg st regRa = ra)
    (hload : CodeLoaded st.mem basePc (encodeProgram prog))
    (hrun : runUntilPc basePc (encodeProgram prog) ra fuel st = .ok stF) :
    runUntilPcUnified ra fuel st = .ok stF ∧ CodeLoaded stF.mem basePc (encodeProgram prog) := by
  have hcodeLen : (encodeProgram prog).length = prog.length * 4 := encodeProgram_length prog
  induction fuel generalizing st idx with
  | zero =>
      have hpcNat : st.pc.toNat = basePc.toNat + idx * 4 := by
        rw [hpc, uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
            uint32_toNat_ofNat_small (by omega)]
      have hne : st.pc ≠ ra := uint32_ne_of_toNat_ne (by omega)
      unfold runUntilPc at hrun
      simp [beq_false_of_ne hne] at hrun
  | succ fuel' ih =>
      have hpcNat : st.pc.toNat = basePc.toNat + idx * 4 := by
        rw [hpc, uint32_add_toNat_no_wrap (by rw [uint32_toNat_ofNat_small (by omega)]; omega),
            uint32_toNat_ofNat_small (by omega)]
      have hne : st.pc ≠ ra := uint32_ne_of_toNat_ne (by omega)
      unfold runUntilPc at hrun
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hs : stepBytes basePc (encodeProgram prog) st with
      | trap r => simp [hs] at hrun
      | outOfFuel => simp [hs] at hrun
      | ok st1 =>
          simp only [hs] at hrun
          have hstepU : stepUnified st = .ok st1 := by
            rw [stepUnified_eq_stepBytes basePc (encodeProgram prog) st hload hbaseAlign
                  (by omega) (by omega) (by omega) (by omega), hs]
          unfold runUntilPcUnified
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hstepU]
          by_cases hlt : idx < bodyEnd
          · have hget := List.getElem?_eq_getElem (show idx < prog.length by omega)
            have hstepAt := stepBytes_at_idx prog hwf basePc hbaseAlign hbaseBound st idx
              (prog[idx]'(by omega)) (by omega) hget hpc
            rw [hstepAt] at hs
            rcases stepInstr_safe_preserves (prog[idx]'(by omega)) basePc spFrame ra (encodeProgram prog)
                fb bodyEnd idx st st1 (hsafeBody idx _ hidxLo hlt hget) hbaseAlign (by omega) (by omega)
                hspAlign hspBound (by omega) hidxLo hlt hpc (hsp hlt) hra hload hs with
              ⟨hsp1, hra1, hload1, idx', hidx'Lo, hidx'Hi, hpc1⟩
            exact ih st1 idx' hidx'Lo (by omega) hpc1 (fun _ => hsp1) hra1 hload1 hrun
          · by_cases heq0 : idx = bodyEnd
            · rw [heq0] at hpc
              have hstepAt := stepBytes_at_idx prog hwf basePc hbaseAlign hbaseBound st bodyEnd
                (.addi regSp regSp (UInt32.ofNat fb)) (by omega) hepi0 hpc
              rw [hstepAt] at hs
              simp only [stepInstr, ExecOutcome.ok.injEq] at hs
              subst hs
              have hpc1 : st.pc + 4 = basePc + UInt32.ofNat ((bodyEnd + 1) * 4) := by
                rw [hpc]; exact pc_add_four basePc bodyEnd
              have hra1 : readReg { st with regs := writeReg st regSp (readReg st regSp + sext12 (UInt32.ofNat fb)),
                                            pc := st.pc + 4, steps := st.steps + 1 } regRa = ra := by
                rw [readReg_writeReg_ne _ regSp regRa _ (by decide)]; exact hra
              exact ih _ (bodyEnd + 1) (by omega) (by omega) hpc1 (fun h => False.elim (by omega)) hra1 hload hrun
            · have heq1 : idx = bodyEnd + 1 := by omega
              rw [heq1] at hpc
              have hstepAt := stepBytes_at_idx prog hwf basePc hbaseAlign hbaseBound st (bodyEnd + 1)
                (.jalr regZero regRa 0) (by omega) hepi1 hpc
              rw [hstepAt] at hs
              have htargetRa : (readReg st regRa + sext12 0) &&& 0xFFFFFFFE = ra := by
                rw [hra, show sext12 0 = 0 from by decide, UInt32.add_zero]
                apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq
                intro i
                change (ra.toNat &&& (0xFFFFFFFE : UInt32).toNat).testBit i = ra.toNat.testBit i
                rw [Nat.testBit_and]
                by_cases h0 : i = 0
                · subst h0; rw [Nat.testBit_zero]; simp [show ra.toNat % 2 = 0 by omega]
                · by_cases hi : i < 32
                  · have hm : (0xFFFFFFFE : UInt32).toNat.testBit i = true := by
                      have hval : (0xFFFFFFFE : UInt32).toNat = (2 ^ 31 - 1) <<< 1 := rfl
                      rw [hval, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
                      simp [show 1 ≤ i by omega, show i - 1 < 31 by omega]
                    rw [hm, Bool.and_true]
                  · have hltR : ra.toNat < 4294967296 := ra.toBitVec.isLt
                    have hr0 : ra.toNat.testBit i = false :=
                      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltR
                        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))
                    simp [hr0]
              simp only [stepInstr, htargetRa, hraAlign, beq_self_eq_true, ↓reduceIte, ExecOutcome.ok.injEq] at hs
              subst hs
              unfold runUntilPc at hrun
              simp only [beq_self_eq_true, ↓reduceIte, ExecOutcome.ok.injEq] at hrun
              subst hrun
              refine ⟨?_, hload⟩
              unfold runUntilPcUnified
              simp only [beq_self_eq_true, ↓reduceIte]

/--
  Full Unified Von Neumann Memory Semantic Preservation Theorem for the Lean Reference RV32I Compiler:
  Executing directly from unified mutable RAM `st0.mem` (where `.text` bytes `compiled.codeBytes`
  are loaded at `[basePc, basePc + compiled.codeBytes.length)` and the stack frame
  `[initSp - compiled.frameBytes, initSp)` is explicitly disjoint from `.text`):
  - fetches every instruction directly from `st.mem` (no separate immutable code store),
  - terminates within `compiled.instrs.length` instructions (zero traps),
  - reaches `pc = ra`,
  - returns `a0 = MiniIR.evalModule m args`,
  - restores `sp = initSp`, `ra`, and all 12 callee-saved registers (`s0..s11`),
  - touches ONLY `[initSp - compiled.frameBytes, initSp)` (and preserves `.text` in `stFinal.mem`).
-/
theorem rv32i_compiled_exec_unified_correct
    (m : MiniIR.Module) (f : MiniIR.Function) (compiled : CompiledRv32iSpec)
    (args : List UInt32) (basePc initSp ra : UInt32) (st0 : MachineState)
    (hf : m.functions = [f])
    (hcomp : compileToRv32i m = some compiled)
    (hargsLen : args.length = f.paramCount)
    (hbaseAlign : basePc.toNat % 4 = 0)
    (hbaseBound : basePc.toNat + compiled.codeBytes.length < 4294967296)
    (hspAlign : initSp.toNat % 16 = 0)
    (hspRoom : compiled.frameBytes ≤ initSp.toNat)
    (hdisj : initSp.toNat ≤ basePc.toNat ∨
             basePc.toNat + compiled.codeBytes.length ≤ initSp.toNat - compiled.frameBytes)
    (hload : CodeLoaded st0.mem basePc compiled.codeBytes)
    (hraAlign : ra.toNat % 4 = 0)
    (hraOut : ra.toNat < basePc.toNat ∨ basePc.toNat + compiled.codeBytes.length ≤ ra.toNat)
    (hpc0 : st0.pc = basePc)
    (hsp0 : readReg st0 regSp = initSp)
    (hra0 : readReg st0 regRa = ra)
    (hargsRegs : ∀ k (hk : k < f.paramCount), readReg st0 (10 + k) = args[k]'(by omega)) :
    ∃ res stFinal,
      MiniIR.evalModule m args = some res ∧
      runUntilPcUnified ra (compiled.instrs.length + 1) st0 = .ok stFinal ∧
      stFinal.pc = ra ∧
      readReg stFinal regA0 = res ∧
      readReg stFinal regSp = initSp ∧
      readReg stFinal regRa = ra ∧
      (∀ r ∈ calleeSavedRegs, readReg stFinal r = readReg st0 r) ∧
      (∀ addr : UInt32,
        (addr.toNat < initSp.toNat - compiled.frameBytes ∨ initSp.toNat ≤ addr.toNat) →
        stFinal.mem addr = st0.mem addr) ∧
      CodeLoaded stFinal.mem basePc compiled.codeBytes ∧
      stFinal.steps ≤ st0.steps + compiled.instrs.length := by
  rcases rv32i_compiled_exec_correct m f compiled args basePc initSp ra st0 hf hcomp
      hargsLen hbaseAlign hbaseBound hspAlign hspRoom hraAlign hraOut hpc0 hsp0 hra0 hargsRegs with
    ⟨res, stFinal, heval, hrunSplit, hpcF, ha0F, hspF, hraF, hcsF, hmemF, hstepsF⟩
  have hwfAll := (compileToRv32i_instrs_wf m compiled hcomp).1
  rcases compileToRv32i_eq_some hcomp with ⟨f', bi, _, _, hf', hsf, hce, rfl⟩
  rw [hf] at hf'; injection hf' with hfeq; subst hfeq
  rcases hsf with ⟨_, hp, hl, _, hwfExpr, hnodes, hstack, _⟩
  simp only [maxParams, maxExtraLocals, maxStackDepth] at hp hl hstack
  let totalLocals := f.paramCount + f.localCount
  let fb := computeFrameBytes totalLocals (stackDepth f.body)
  let pro := compilePrologue f.paramCount f.localCount fb
  let epi := compileEpilogue fb
  let prog := pro ++ bi ++ epi
  let bodyEnd := pro.length + bi.length
  have hfbProps := computeFrameBytes_props totalLocals (stackDepth f.body) (by omega) (by omega)
  have hproLen : pro.length = 1 + f.paramCount + f.localCount := compilePrologue_length f.paramCount f.localCount fb hp
  have hpsLen : (compileParamStores f.paramCount).length = f.paramCount := compileParamStores_length f.paramCount hp
  have hzlLen : (compileExtraLocalZeros f.paramCount f.localCount).length = f.localCount :=
    compileExtraLocalZerosAux_length f.paramCount 0 f.localCount
  have hepiLen : epi.length = 2 := compileEpilogue_length fb
  have hprogLen : prog.length = bodyEnd + 2 := by
    simp only [prog, bodyEnd, List.length_append, hepiLen]
  have hcodeLen : (encodeProgram prog).length = prog.length * 4 := encodeProgram_length prog
  dsimp only at hbaseBound hspRoom hdisj hload hraOut hrunSplit hwfAll ⊢
  have hbaseBound' : basePc.toNat + prog.length * 4 < 4294967296 := by
    have h1 : basePc.toNat + (encodeProgram prog).length < 4294967296 := hbaseBound
    omega
  have hspRoom' : fb ≤ initSp.toNat := hspRoom
  have hdisj' : initSp.toNat ≤ basePc.toNat ∨ basePc.toNat + prog.length * 4 ≤ initSp.toNat - fb := by
    have h1 : initSp.toNat ≤ basePc.toNat ∨ basePc.toNat + (encodeProgram prog).length ≤ initSp.toNat - fb := hdisj
    omega
  have hraOut' : ra.toNat < basePc.toNat ∨ basePc.toNat + prog.length * 4 ≤ ra.toNat := by
    have h1 : ra.toNat < basePc.toNat ∨ basePc.toNat + (encodeProgram prog).length ≤ ra.toNat := hraOut
    omega
  have hload' : CodeLoaded st0.mem basePc (encodeProgram prog) := hload
  have hrunSplit' : runUntilPc basePc (encodeProgram prog) ra (prog.length + 1) st0 = .ok stFinal := hrunSplit
  have hpro0 : prog[0]? = some (.addi regSp regSp ((0 - UInt32.ofNat fb) &&& 0xFFF)) := by
    simp only [prog, pro, compilePrologue, List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_zero]
  have hepi0 : prog[bodyEnd]? = some (.addi regSp regSp (UInt32.ofNat fb)) := by
    simp only [prog, bodyEnd, epi, compileEpilogue]
    rw [List.getElem?_append_right (by simp), List.length_append, Nat.sub_self]; rfl
  have hepi1 : prog[bodyEnd + 1]? = some (.jalr regZero regRa 0) := by
    simp only [prog, bodyEnd, epi, compileEpilogue]
    rw [List.getElem?_append_right (by simp), List.length_append]
    have h1 : pro.length + bi.length + 1 - (pro.length + bi.length) = 1 := by omega
    rw [h1]; rfl
  have hsafeBody : ∀ k x, 1 ≤ k → k < bodyEnd → prog[k]? = some x → SafeBodyInstr fb bodyEnd k x := by
    intro k x hk1 hk2 hget
    have hltEpi : k < (pro ++ bi).length := by simp [bodyEnd] at hk2 ⊢; omega
    rw [show prog = (pro ++ bi) ++ epi from rfl, List.getElem?_append_left hltEpi] at hget
    rcases getElem?_append_cases hget with ⟨hkPro, hgetPro⟩ | ⟨hgePro, hgetBi⟩
    · simp only [pro, compilePrologue] at hgetPro
      rcases getElem?_append_cases hgetPro with ⟨hkP, hgetP⟩ | ⟨_, hgetZL⟩
      · rcases getElem?_append_cases hgetP with ⟨hk0, _⟩ | ⟨_, hgetPS⟩
        · simp at hk0; omega
        · exact compileParamStores_safe f.paramCount totalLocals fb bodyEnd k hp (by omega) (by omega) x
            (List.mem_of_getElem? hgetPS)
      · exact compileExtraLocalZerosAux_safe f.paramCount 0 f.localCount fb bodyEnd k hp (by omega) (by omega) x
          (List.mem_of_getElem? hgetZL)
    · have hkEq : k = pro.length + (k - pro.length) := by omega
      rw [hkEq]
      exact compileExpr_safe totalLocals 0 pro.length bodyEnd fb f.body bi
        (by omega) (by omega) (by omega) hnodes hwfExpr hce (by simp [bodyEnd]) (k - pro.length) x hgetBi
  -- Step 0: execute addi sp, sp, -fb on unified RAM
  have hpc0' : st0.pc = basePc + UInt32.ofNat (0 * 4) := by simpa using hpc0
  have hne0 : st0.pc ≠ ra := uint32_ne_of_toNat_ne (by rw [hpc0]; omega)
  have hstep0 := stepBytes_at_idx prog hwfAll basePc hbaseAlign hbaseBound' st0 0 _ (by omega) hpro0 hpc0'
  let spFrame : UInt32 := UInt32.ofNat (initSp.toNat - fb)
  have hinitSpLt : initSp.toNat < 4294967296 := initSp.toBitVec.isLt
  have hspFrameNat : spFrame.toNat = initSp.toNat - fb := uint32_toNat_ofNat_small (by omega)
  have hsubSp : initSp + sext12 ((0 - UInt32.ofNat fb) &&& 0xFFF) = spFrame := by
    by_cases hfb0 : fb = 0
    · have hz : sext12 ((0 - UInt32.ofNat fb) &&& 0xFFF) = 0 := by rw [hfb0]; decide
      rw [hz, UInt32.add_zero]
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change initSp.toNat = spFrame.toNat; rw [hspFrameNat]; omega
    · have hnegNat : (0 - UInt32.ofNat fb).toNat = 4294967296 - fb := by
        have h1 : (0 - UInt32.ofNat fb).toNat =
                  (4294967296 - (UInt32.ofNat fb).toNat + (0 : UInt32).toNat) % 4294967296 :=
          BitVec.toNat_sub (0 : BitVec 32) (UInt32.ofNat fb).toBitVec
        rw [h1, uint32_toNat_ofNat_small (by omega)]
        change (4294967296 - fb + 0) % 4294967296 = 4294967296 - fb
        exact Nat.mod_eq_of_lt (by omega)
      have hsext : sext12 ((0 - UInt32.ofNat fb) &&& 0xFFF) = 0 - UInt32.ofNat fb :=
        sext12_of_ge_neg2048 (0 - UInt32.ofNat fb) (by omega)
      rw [hsext]
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (initSp.toNat + (0 - UInt32.ofNat fb).toNat) % 4294967296 = spFrame.toNat
      rw [hnegNat, hspFrameNat]
      have hwrap : initSp.toNat + (4294967296 - fb) = (initSp.toNat - fb) + 4294967296 := by omega
      rw [hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let st1 : MachineState :=
    { st0 with regs := writeReg st0 regSp spFrame, pc := st0.pc + 4, steps := st0.steps + 1 }
  have hok0 : stepBytes basePc (encodeProgram prog) st0 = .ok st1 := by
    rw [hstep0]; simp only [stepInstr, hsp0, hsubSp, st1]
  have hstepU0 : stepUnified st0 = .ok st1 := by
    rw [stepUnified_eq_stepBytes basePc (encodeProgram prog) st0 hload' hbaseAlign
          (by omega) (by rw [hpc0]; exact hbaseAlign) (by rw [hpc0]; omega) (by rw [hpc0]; omega), hok0]
  unfold runUntilPc at hrunSplit'
  simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hok0] at hrunSplit'
  have hpc1 : st1.pc = basePc + UInt32.ofNat (1 * 4) := by
    simp only [st1, hpc0']; exact pc_add_four basePc 0
  have hsp1 : readReg st1 regSp = spFrame := readReg_writeReg_same st0 regSp spFrame (by decide)
  have hra1 : readReg st1 regRa = ra := by
    rw [readReg_writeReg_ne st0 regSp regRa spFrame (by decide)]; exact hra0
  rcases runUntilPcUnified_body prog basePc spFrame ra fb bodyEnd hwfAll hprogLen hsafeBody hepi0 hepi1
      hbaseAlign hbaseBound' (by omega) (by omega) (by omega) hraAlign hraOut'
      prog.length st1 stFinal 1 (by omega) (by omega) hpc1 (fun _ => hsp1) hra1 hload' hrunSplit' with
    ⟨hrunU1, hloadF⟩
  have hrunU : runUntilPcUnified ra (prog.length + 1) st0 = .ok stFinal := by
    unfold runUntilPcUnified
    simp only [beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte, hstepU0]
    exact hrunU1
  exact ⟨res, stFinal, heval, hrunU, hpcF, ha0F, hspF, hraF, hcsF, hmemF, hloadF, hstepsF⟩

end Magnetite.Proofs.Rv32iSemanticPreservation
