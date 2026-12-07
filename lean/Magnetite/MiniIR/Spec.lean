/-
  Magnetite Milestone 1 — Fixed Formal Specification of MiniIR v1.

  MiniIR is intentionally target-independent: it contains no WebAssembly,
  RV32I, or ARM64 opcodes or ABI assumptions.
-/

namespace Magnetite.MiniIR

/-- Fixed schema version for MiniIR Milestone 1. -/
def miniIRVersion : Nat := 1

/-- Static profile limits for Milestone 1. -/
def profileIdWasm10Pure : Nat := 1
def maxParams : Nat := 4
def maxExtraLocals : Nat := 16
def maxStackDepth : Nat := 64
def maxControlDepth : Nat := 32
def maxExprNodes : Nat := 1024
def maxExportNameLen : Nat := 64

/-- Target-independent 32-bit binary operators. -/
inductive BinOp where
  | add
  | sub
  | and
  | or
  | xor
  | shl
  | shrU
  | eq
  | ne
  | ltU
  | leU
  | gtU
  | geU
  | divS
  deriving DecidableEq, Repr

/-- Target-independent structured expressions. -/
inductive Expr where
  | const (v : UInt32)
  | localGet (idx : Nat)
  | localLet (idx : Nat) (val : Expr) (body : Expr)
  | binary (op : BinOp) (lhs : Expr) (rhs : Expr)
  | ifElse (cond : Expr) (thenBr : Expr) (elseBr : Expr)
  | unsupported (tag : Nat)
  deriving DecidableEq, Repr

/-- A single MiniIR function. -/
structure Function where
  name : List UInt8
  paramCount : Nat
  localCount : Nat
  resultCount : Nat
  body : Expr
  deriving DecidableEq, Repr

/-- A versioned MiniIR module. -/
structure Module where
  version : Nat
  featureFlags : Nat
  functions : List Function
  deriving DecidableEq, Repr

/-- Compiler profile configuration. -/
structure Config where
  profileId : Nat
  maxParams : Nat
  maxExtraLocals : Nat
  maxStackDepth : Nat
  maxControlDepth : Nat
  maxExprNodes : Nat
  maxExportNameLen : Nat
  deriving DecidableEq, Repr

def Config.milestone1 : Config :=
  { profileId := Magnetite.MiniIR.profileIdWasm10Pure
    maxParams := Magnetite.MiniIR.maxParams
    maxExtraLocals := Magnetite.MiniIR.maxExtraLocals
    maxStackDepth := Magnetite.MiniIR.maxStackDepth
    maxControlDepth := Magnetite.MiniIR.maxControlDepth
    maxExprNodes := Magnetite.MiniIR.maxExprNodes
    maxExportNameLen := Magnetite.MiniIR.maxExportNameLen }

/-- Supported binary operators in Milestone 1 (pure, total, non-trapping). -/
def isSupportedBinOp : BinOp → Bool
  | .divS => false
  | _ => true

def SupportedBinOp (op : BinOp) : Prop :=
  isSupportedBinOp op = true

/-- Valid export name: non-empty, bounded length, printable ASCII (`0x21..=0x7E`). -/
def isPrintableAsciiByte (b : UInt8) : Bool :=
  0x21 ≤ b && b ≤ 0x7E

def isValidExportName (name : List UInt8) : Bool :=
  1 ≤ name.length && name.length ≤ maxExportNameLen && name.all isPrintableAsciiByte

def ValidExportName (name : List UInt8) : Prop :=
  isValidExportName name = true

/-- Exact mathematical AST node count. -/
def nodeCount : Expr → Nat
  | .const _ => 1
  | .localGet _ => 1
  | .localLet _ v b => 1 + nodeCount v + nodeCount b
  | .binary _ l r => 1 + nodeCount l + nodeCount r
  | .ifElse c t e => 1 + nodeCount c + nodeCount t + nodeCount e
  | .unsupported _ => 1

/-- Exact mathematical peak operand-stack depth required above entry stack height. -/
def stackDepth : Expr → Nat
  | .const _ => 1
  | .localGet _ => 1
  | .localLet _ v b => max (stackDepth v) (stackDepth b)
  | .binary _ l r => max (stackDepth l) (1 + stackDepth r)
  | .ifElse c t e => max (stackDepth c) (max (stackDepth t) (stackDepth e))
  | .unsupported _ => 0

/-- Exact mathematical peak structured `if/else` control nesting depth. -/
def controlDepth : Expr → Nat
  | .const _ => 0
  | .localGet _ => 0
  | .localLet _ v b => max (controlDepth v) (controlDepth b)
  | .binary _ l r => max (controlDepth l) (controlDepth r)
  | .ifElse c t e => max (controlDepth c) (1 + max (controlDepth t) (controlDepth e))
  | .unsupported _ => 0

/-- Expression well-formedness relative to `totalLocals`. -/
def exprWellFormedB (totalLocals : Nat) : Expr → Bool
  | .const _ => true
  | .localGet idx => idx < totalLocals
  | .localLet idx v b => idx < totalLocals && exprWellFormedB totalLocals v && exprWellFormedB totalLocals b
  | .binary op l r => isSupportedBinOp op && exprWellFormedB totalLocals l && exprWellFormedB totalLocals r
  | .ifElse c t e => exprWellFormedB totalLocals c && exprWellFormedB totalLocals t && exprWellFormedB totalLocals e
  | .unsupported _ => false

def ExprWellFormed (totalLocals : Nat) (e : Expr) : Prop :=
  exprWellFormedB totalLocals e = true

/-- Exact supported-domain predicate for a single function. -/
def SupportedFunction (f : Function) : Prop :=
  ValidExportName f.name ∧
  f.paramCount ≤ maxParams ∧
  f.localCount ≤ maxExtraLocals ∧
  f.resultCount = 1 ∧
  ExprWellFormed (f.paramCount + f.localCount) f.body ∧
  nodeCount f.body ≤ maxExprNodes ∧
  stackDepth f.body ≤ maxStackDepth ∧
  controlDepth f.body ≤ maxControlDepth

/-- Exact supported-domain predicate for a MiniIR v1 module. -/
def SupportedModule (m : Module) : Prop :=
  m.version = miniIRVersion ∧
  m.featureFlags = 0 ∧
  ∃ f, m.functions = [f] ∧ SupportedFunction f

/-- Valid configuration predicate. -/
def ValidConfig (c : Config) : Prop :=
  c = Config.milestone1

/-- Reference evaluation of a 32-bit binary operator. -/
def evalBinOp (op : BinOp) (lhs rhs : UInt32) : Option UInt32 :=
  match op with
  | .add => some (lhs + rhs)
  | .sub => some (lhs - rhs)
  | .and => some (lhs &&& rhs)
  | .or => some (lhs ||| rhs)
  | .xor => some (lhs ^^^ rhs)
  | .shl => some (lhs <<< (rhs &&& 31))
  | .shrU => some (lhs >>> (rhs &&& 31))
  | .eq => some (if lhs == rhs then 1 else 0)
  | .ne => some (if lhs != rhs then 1 else 0)
  | .ltU => some (if lhs < rhs then 1 else 0)
  | .leU => some (if lhs ≤ rhs then 1 else 0)
  | .gtU => some (if lhs > rhs then 1 else 0)
  | .geU => some (if lhs ≥ rhs then 1 else 0)
  | .divS => none

/-- Reference left-to-right big-step evaluation of a MiniIR expression. -/
def evalExpr : Expr → List UInt32 → Option (UInt32 × List UInt32)
  | .const v, env => some (v, env)
  | .localGet idx, env =>
      match env[idx]? with
      | some v => some (v, env)
      | none => none
  | .localLet idx val body, env => do
      let (v, env1) ← evalExpr val env
      if idx < env1.length then
        evalExpr body (env1.set idx v)
      else
        none
  | .binary op l r, env => do
      let (lv, env1) ← evalExpr l env
      let (rv, env2) ← evalExpr r env1
      let res ← evalBinOp op lv rv
      some (res, env2)
  | .ifElse c t e, env => do
      let (cv, env1) ← evalExpr c env
      if cv ≠ 0 then
        evalExpr t env1
      else
        evalExpr e env1
  | .unsupported _, _ => none

/-- Reference evaluation of a MiniIR v1 module on 32-bit arguments. -/
def evalModule (m : Module) (args : List UInt32) : Option UInt32 :=
  if m.version != miniIRVersion then none
  else if m.featureFlags != 0 then none
  else match m.functions with
  | [f] =>
      if f.resultCount != 1 then none
      else if args.length != f.paramCount then none
      else
        let initEnv := args ++ List.replicate f.localCount 0
        (evalExpr f.body initEnv).map Prod.fst
  | _ => none

/-- `evalExpr` preserves local-environment length whenever it succeeds. -/
theorem evalExpr_preserves_len
    (e : Expr) (env : List UInt32) (v : UInt32) (env' : List UInt32)
    (h : evalExpr e env = some (v, env')) :
    env'.length = env.length := by
  induction e generalizing env v env' with
  | const c =>
      simp [evalExpr] at h
      rcases h with ⟨_, rfl⟩
      rfl
  | localGet idx =>
      simp only [evalExpr] at h
      cases hget : env[idx]? with
      | none => simp [hget] at h
      | some x =>
          simp [hget] at h
          rcases h with ⟨_, rfl⟩
          rfl
  | localLet idx val body ihv ihb =>
      simp only [evalExpr, Option.bind_eq_bind] at h
      cases hv : evalExpr val env with
      | none => simp [hv] at h
      | some p =>
          rcases p with ⟨v1, env1⟩
          simp only [hv, Option.bind_some] at h
          split at h
          · have h1 := ihv env v1 env1 hv
            have h2 := ihb (env1.set idx v1) v env' h
            simp [List.length_set] at h2
            omega
          · simp at h
  | binary op l r ihl ihr =>
      simp only [evalExpr, Option.bind_eq_bind] at h
      cases hl : evalExpr l env with
      | none => simp [hl] at h
      | some pl =>
          rcases pl with ⟨lv, env1⟩
          simp only [hl, Option.bind_some] at h
          cases hr : evalExpr r env1 with
          | none => simp [hr] at h
          | some pr =>
              rcases pr with ⟨rv, env2⟩
              simp only [hr, Option.bind_some] at h
              cases hop : evalBinOp op lv rv with
              | none => simp [hop] at h
              | some res =>
                  simp [hop] at h
                  rcases h with ⟨_, rfl⟩
                  have h1 := ihl env lv env1 hl
                  have h2 := ihr env1 rv env2 hr
                  omega
  | ifElse c t e ihc iht ihe =>
      simp only [evalExpr, Option.bind_eq_bind] at h
      cases hc : evalExpr c env with
      | none => simp [hc] at h
      | some pc =>
          rcases pc with ⟨cv, env1⟩
          simp only [hc, Option.bind_some] at h
          have h1 := ihc env cv env1 hc
          split at h
          · have h2 := iht env1 v env' h; omega
          · have h2 := ihe env1 v env' h; omega
  | unsupported _ =>
      simp [evalExpr] at h

/-- Every supported binary op evaluates totally. -/
theorem evalBinOp_total (op : BinOp) (lhs rhs : UInt32) (h : SupportedBinOp op) :
    ∃ v, evalBinOp op lhs rhs = some v := by
  cases op <;> simp [SupportedBinOp, isSupportedBinOp, evalBinOp] at h ⊢

/-- Every well-formed MiniIR expression terminates deterministically on any environment of sufficient length. -/
theorem evalExpr_total
    (e : Expr) (env : List UInt32)
    (hwf : ExprWellFormed env.length e) :
    ∃ v env', evalExpr e env = some (v, env') ∧ env'.length = env.length := by
  induction e generalizing env with
  | const c =>
      exact ⟨c, env, rfl, rfl⟩
  | localGet idx =>
      simp [ExprWellFormed, exprWellFormedB] at hwf
      have hget : ∃ x, env[idx]? = some x := ⟨env[idx], List.getElem?_eq_getElem hwf⟩
      rcases hget with ⟨x, hx⟩
      exact ⟨x, env, by simp [evalExpr, hx], rfl⟩
  | localLet idx val body ihv ihb =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hidx, hval⟩, hbody⟩
      rcases ihv env hval with ⟨v1, env1, hv1, hlen1⟩
      have hidx1 : idx < env1.length := by omega
      have hbody' : ExprWellFormed (env1.set idx v1).length body := by
        simpa [ExprWellFormed, List.length_set, hlen1] using hbody
      rcases ihb (env1.set idx v1) hbody' with ⟨v2, env2, hv2, hlen2⟩
      refine ⟨v2, env2, ?_, ?_⟩
      · simp [evalExpr, hv1, hidx1, hv2]
      · simp [List.length_set] at hlen2; omega
  | binary op l r ihl ihr =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hop, hl⟩, hr⟩
      rcases ihl env hl with ⟨lv, env1, hlv, hlen1⟩
      have hr' : ExprWellFormed env1.length r := by simpa [ExprWellFormed, hlen1] using hr
      rcases ihr env1 hr' with ⟨rv, env2, hrv, hlen2⟩
      rcases evalBinOp_total op lv rv hop with ⟨res, hres⟩
      exact ⟨res, env2, by simp [evalExpr, hlv, hrv, hres], by omega⟩
  | ifElse c t e ihc iht ihe =>
      simp [ExprWellFormed, exprWellFormedB, Bool.and_eq_true] at hwf
      rcases hwf with ⟨⟨hc, ht⟩, he⟩
      rcases ihc env hc with ⟨cv, env1, hcv, hlen1⟩
      by_cases hnz : cv ≠ 0
      · have ht' : ExprWellFormed env1.length t := by simpa [ExprWellFormed, hlen1] using ht
        rcases iht env1 ht' with ⟨vt, env2, hvt, hlen2⟩
        exact ⟨vt, env2, by simp [evalExpr, hcv, hnz, hvt], by omega⟩
      · have he' : ExprWellFormed env1.length e := by simpa [ExprWellFormed, hlen1] using he
        rcases ihe env1 he' with ⟨ve, env2, hve, hlen2⟩
        exact ⟨ve, env2, by simp [evalExpr, hcv, hnz, hve], by omega⟩
  | unsupported _ =>
      simp [ExprWellFormed, exprWellFormedB] at hwf

/-- Every supported MiniIR module evaluates totally on every admitted argument vector. -/
theorem evalModule_total
    (m : Module) (f : Function) (args : List UInt32)
    (hsupp : SupportedModule m)
    (hf : m.functions = [f])
    (hargs : args.length = f.paramCount) :
    ∃ v, evalModule m args = some v := by
  rcases hsupp with ⟨hver, hfeat, f', hf', hsf⟩
  rw [hf] at hf'
  injection hf' with hfeq
  subst hfeq
  rcases hsf with ⟨_, _, _, hres, hwf, _, _, _⟩
  let initEnv := args ++ List.replicate f.localCount 0
  have hlen : initEnv.length = f.paramCount + f.localCount := by
    simp [initEnv, hargs]
  have hwf' : ExprWellFormed initEnv.length f.body := by
    simpa [ExprWellFormed, hlen] using hwf
  rcases evalExpr_total f.body initEnv hwf' with ⟨v, env', hv, _⟩
  refine ⟨v, ?_⟩
  simp [evalModule, hver, hfeat, hf, hres, hargs, initEnv, hv]

end Magnetite.MiniIR
