module

public import OAI.NumberTheory.Langlands.LatticeModifications.RegisterMark
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ticket

/-!
# A passbook

At a given station and financial stage (desk with its geometry data),
a ticket from sections to a paying display. Each script issues a charge,
bounded through width fare if the script is eligible.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

variable {σ : Type} {L : Lab σ}

/-- Paying data for one stage. -/
structure Passbook (A : Scene L) (d : Direction L) where
  till : Till d
  seed : A.seed.Rep till.home.C.Obj

namespace Passbook

variable {A : Scene L} {d : Direction L} (P : A.Passbook d) (m : Seal.Mode)

/-- Salary. -/
def issue (s : d.desk.Script) : (A.sec m).C.Obj → ℂ :=
  A.tender m P.till.home d.old P.seed (P.till.register.pay s)

structure Valid (dim : ℕ) : Prop where
  finite : Finite σ
  valid : P.till.Valid dim
  sold : A.Sold m P.till.home d.old P.seed

end Passbook

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
