module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shutter

/-!
# Canonical readers

`Viewer.reader`: direct reading on full values (no cuts), useful when depth
is zero. `Office.reader`: ratio reading, via snapshots in amber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable [Serre.Available.{0}]
variable {I D : Type} {M : Machine I}

@[instance_reducible]
def Viewer.reader (v : Viewer M) (U : UFrame I) : Reader M D where
  heart := glass U (fun i => (v.lamp i).H)
  obj p := (U.ranked _).totalObj (v.obj p.box)
  map _ _ f := (U.ranked _).totalMap _ _ (v.map f)

namespace Office
variable (o : Office M D)

abbrev ink := fun i => (o.lamp i).film

@[instance_reducible]
def ports (p : Sheet M.N D) : Ports o.ink :=
  fun i => ⟨o.obj p.box i, o.room p false i, o.room p true i⟩

@[instance_reducible]
def reader (U : UFrame I) : Reader M D where
  heart := amber U o.ink
  obj p := pixel U (o.ports p)
  map p q f := flash U (o.ports p) (o.ports q) (o.map f)

end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
