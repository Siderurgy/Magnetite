import Magnetite.MiniIRv2.OptValidatorSpec
import Magnetite.Rv32i.V2ValidatorSpec
import Magnetite.Rv32i.V2BootImageSpec

/-!
# DAL-A RV32I & Boot-Image Branch Traceability Specification (`V2BranchTraceSpec`)

Pure, structurally recursive Lean 4 specification mirroring
`crates/magnetite-v2-validator/src/rv32i_trace.rs`.
-/

namespace Magnetite.Rv32i.V2BranchTraceSpec

open Magnetite.MiniIRv2
open Magnetite.MiniIRv2.OptValidator
open Magnetite.Rv32i
open Magnetite.Rv32i.Encode
open Magnetite.Rv32i.V2ValidatorSpec
open Magnetite.Rv32i.V2BootImageSpec

inductive Rv32iBranchTraceKind where
  | emitted
      (optBlock : Nat)
      (branchPcOffset : Nat)
      (isBne : Bool)
      (condReg : Reg)
      (thenEdgePcOffset : Nat)
      (elseEdgePcOffset : Nat)
      (thenBlockPcOffset : Nat)
      (elseBlockPcOffset : Nat)
  | constantFolded (taken : Bool)
  | sameTargetFolded
  | jumpThreaded
  | deadBlock
  deriving Repr, DecidableEq

structure Rv32iBranchTraceEntry where
  funcIdx   : Nat
  origBlock : Nat
  kind      : Rv32iBranchTraceKind
  deriving Repr, DecidableEq

inductive Rv32iBootBranchTraceKind where
  | emitted
      (optBlock : Nat)
      (branchPcOffset : Nat)
      (branchPc : UInt32)
      (isBne : Bool)
      (condReg : Reg)
      (thenEdgePc : UInt32)
      (elseEdgePc : UInt32)
      (thenBlockPc : UInt32)
      (elseBlockPc : UInt32)
  | constantFolded (taken : Bool)
  | sameTargetFolded
  | jumpThreaded
  | deadBlock
  deriving Repr, DecidableEq

structure Rv32iBootBranchTraceEntry where
  funcIdx   : Nat
  origBlock : Nat
  kind      : Rv32iBootBranchTraceKind
  deriving Repr, DecidableEq

def decodeBranchZeroInfo : Instr → Option (Bool × Reg)
  | .beq rs1 rs2 _ => if rs2 == regZero then some (false, rs1) else none
  | .bne rs1 rs2 _ => if rs2 == regZero then some (true, rs1) else none
  | _ => none

def buildRv32iTraceEntry (opt : ModuleV2) (plan : Rv32iPlan) (prog : List Instr)
    (prov : IrBranchProvenance) : Option Rv32iBranchTraceEntry :=
  match prov.outcome with
  | .constantFolded taken => some { funcIdx := prov.funcIdx, origBlock := prov.origBlock, kind := .constantFolded taken }
  | .sameTargetFolded => some { funcIdx := prov.funcIdx, origBlock := prov.origBlock, kind := .sameTargetFolded }
  | .jumpThreaded => some { funcIdx := prov.funcIdx, origBlock := prov.origBlock, kind := .jumpThreaded }
  | .deadBlock => some { funcIdx := prov.funcIdx, origBlock := prov.origBlock, kind := .deadBlock }
  | .surviving optBlock =>
      match opt.functions[prov.funcIdx]?, plan.funcs[prov.funcIdx]? with
      | some optF, some fplan =>
          match optF.blocks[optBlock]?, fplan.blocks[optBlock]? with
          | some optB, some bplan =>
              match optB.term with
              | .brIf _ thenTarget _ elseTarget _ =>
                  match fplan.blocks[thenTarget]?, fplan.blocks[elseTarget]? with
                  | some thenBp, some elseBp =>
                      if bplan.brIdx < prog.length && bplan.brIdx + 1 ≤ prog.length && bplan.elseStubIdx ≤ prog.length then
                        match prog[bplan.brIdx]? with
                        | some ins =>
                            match decodeBranchZeroInfo ins with
                            | some (isBne, condReg) =>
                                let branchPcOff := bplan.brIdx * 4
                                let fallPcOff := (bplan.brIdx + 1) * 4
                                let takenPcOff := bplan.elseStubIdx * 4
                                let thenEdgeOff := if isBne then takenPcOff else fallPcOff
                                let elseEdgeOff := if isBne then fallPcOff else takenPcOff
                                let thenBlkOff := thenBp.startIdx * 4
                                let elseBlkOff := elseBp.startIdx * 4
                                some
                                  { funcIdx := prov.funcIdx
                                    origBlock := prov.origBlock
                                    kind := .emitted optBlock branchPcOff isBne condReg
                                              thenEdgeOff elseEdgeOff thenBlkOff elseBlkOff }
                            | none => none
                        | none => none
                      else none
                  | _, _ => none
              | _ => none
          | _, _ => none
      | _, _ => none

def buildRv32iTraceList (opt : ModuleV2) (plan : Rv32iPlan) (prog : List Instr) :
    List IrBranchProvenance → Option (List Rv32iBranchTraceEntry)
  | [] => some []
  | p :: rest =>
      match buildRv32iTraceEntry opt plan prog p, buildRv32iTraceList opt plan prog rest with
      | some e, some es => some (e :: es)
      | _, _ => none

def extractRv32iV2BranchTrace (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan)
    (codeBytes : List UInt8) : Option (List Rv32iBranchTraceEntry) :=
  if !(validateIrOpt orig opt cert && validateRv32iV2 opt plan codeBytes) then none
  else
    match decodeProgram codeBytes, extractIrBranchProvenance orig opt cert with
    | some prog, some provs => buildRv32iTraceList opt plan prog provs
    | _, _ => none

def liftBootTraceEntry (codeBase : UInt32) (e : Rv32iBranchTraceEntry) :
    Rv32iBootBranchTraceEntry :=
  let kind : Rv32iBootBranchTraceKind :=
    match e.kind with
    | .emitted ob brOff isBne condReg thenEdgeOff elseEdgeOff thenBlkOff elseBlkOff =>
        .emitted ob brOff
          (codeBase + UInt32.ofNat brOff)
          isBne condReg
          (codeBase + UInt32.ofNat thenEdgeOff)
          (codeBase + UInt32.ofNat elseEdgeOff)
          (codeBase + UInt32.ofNat thenBlkOff)
          (codeBase + UInt32.ofNat elseBlkOff)
    | .constantFolded taken => .constantFolded taken
    | .sameTargetFolded => .sameTargetFolded
    | .jumpThreaded => .jumpThreaded
    | .deadBlock => .deadBlock
  { funcIdx := e.funcIdx, origBlock := e.origBlock, kind }

def extractRv32iV2BootBranchTrace (orig opt : ModuleV2) (cert : OptCert) (plan : Rv32iPlan)
    (codeBytes : List UInt8) (cfg : BootImageConfig) :
    Option (List Rv32iBootBranchTraceEntry) :=
  match buildRv32iV2BootImage orig opt cert plan codeBytes cfg,
        extractRv32iV2BranchTrace orig opt cert plan codeBytes with
  | some bootImg, some entries =>
      let codeBase := cfg.imageBase + UInt32.ofNat bootImg.stubBytesLen
      some (entries.map (liftBootTraceEntry codeBase))
  | _, _ => none

end Magnetite.Rv32i.V2BranchTraceSpec
