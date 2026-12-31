module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test

/-! # Raw station data: Edict, Reader, seeds and permanent stamp -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open DG

variable {I D ι : Type}

/-- Data for a raw station. Does not include a choice of sub-board
or sealing mode. -/
structure Playbill (M : Machine I) (D ι : Type) where
  edict : Edict M D ι
  reader : Reader M D
  grove : Grove M
  stamp : Stamp M

namespace Playbill

variable [AddCommGroup D] {M : Machine I} (B : Playbill M D ι)

abbrev seeds : Graph := B.grove.seeds B.edict.head.eff

abbrev test : Test ι := B.edict.program.test

def context (i : B.seeds.Obj) : Context M D :=
  ⟨B.stamp, B.grove.sheet i⟩

def plate (i : B.seeds.Obj) (p : Sheet M.N D) := (B.context i).sheet * p

def stampMX {i j : B.seeds.Obj}
    (f : MX M (B.grove.sheet i).box (B.grove.sheet j).box) (p : Sheet M.N D) :
    MX M (B.plate i p).box (B.plate j p).box :=
  (f.wl B.stamp.batch).wr p.box

def roll : Roll B.seeds B.edict.Packet B.reader.heart.C where
  live i p := B.edict.head.Live (B.plate i p.val).tag
  obj i p := B.reader.obj (B.plate i p.val)
  map i {_ _} f := B.reader.map _ _ ((B.edict.program.rep f).wl (B.context i).sheet.box)
  stroke e p := B.reader.map _ _ (B.stampMX (B.grove.mx _ e) p.val)

def studio : Studio ι :=
  ⟨B.test,B.reader.heart,B.seeds,B.roll⟩

abbrev scene (L) := B.studio.stage L

end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
