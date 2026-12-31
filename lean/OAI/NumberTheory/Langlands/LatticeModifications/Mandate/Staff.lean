module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Job
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.RampYear

/-!
# The three appointments

No separation condition between the x and y jobs is needed here;
there *is* an inclusion condition into the pair job z. For example
the same job may hold all three.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}

open PIT Peak

variable {I : Type} {M : Machine I}

structure Staff (M : Machine I) where
  x : Job M
  y : Job M
  z : Job M

namespace Staff

structure Valid (a : Staff M) (U : UFrame I) : Prop where
  x : a.x.Valid U
  y : a.y.Valid U
  z : a.z.Valid U
  left : a.x.Inside U a.z
  right : a.y.Inside U a.z

lemma one {U : UFrame I} {j : Job M} (h : j.Valid U) :
    (Staff.mk j j j).Valid U :=
  have r : j.Inside U j := ⟨.of_forall fun _ => le_rfl, .of_forall fun _ => le_rfl⟩
  ⟨h,h,h,r,r⟩

namespace Valid

variable {a : Staff M} {r : Cab M P}

lemma wharf_x (h : a.Valid r.U) :
    WharfLe (a.x.wharf (r.station P.X)) (a.z.wharf r.wheel) :=
  ⟨rfl,rfl,P.left,h.left.roles,h.left.region⟩

lemma wharf_y (h : a.Valid r.U) :
    WharfLe (a.y.wharf (r.station P.Y)) (a.z.wharf r.wheel) :=
  ⟨rfl,rfl,P.right,h.right.roles,h.right.region⟩

end Valid
end Staff

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
