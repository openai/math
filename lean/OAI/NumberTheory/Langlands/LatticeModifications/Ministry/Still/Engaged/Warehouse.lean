module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Vetting
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Mirror
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Still.Engaged.Arrival
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Advance

/-!
# Depots at the engaged palette
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open CategoryTheory.Langlands

open Filter Supply Costume Emission Lander Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {σ : Script} {P : Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}

variable [LocalCore C] [SemTensor C] [TailTensor C]

namespace Still

variable {a : Still x U t} {H : Fleet R p} {Pch : Legend.Patch l}
  {dim : Finset ℕ → ℝ → ℝ}
  {v : s.Stays t.venue} {f g : Face}
  {lit : a.shot.run.Lit} {k : PIT.Dials I}


namespace Engaged
variable (j : a.Engaged H Pch dim e f g)
include j

lemma depots (d) (P' : Province l) (h : P'.Honest) (inside : P'.inside s.q)
    (p : Pch.OpenAt (P'.legend y (s.slot d)) t.venue) :
    (a.floor H v e lit g k).Depots d P' (a.shot.booklet H (P'.legend y (s.slot d))) where
  honest := h
  inside := inside
  good := (j.wages.good (lit := lit) (Shooting.palette_of_fixed j.fits (.of_forall fun _ => rfl)
    (j.wingNE d) ((g.onSlots_subset _).trans j.sub) (j.wingSlots d).symm p)).dial k
  labels := labels_province d P'

lemma warehouses {allows} (p : Range t Pch s allows) :
    (a.floor H v e lit g k).Warehouses allows :=
  fun _ _ r => by
    obtain ⟨h,i,z⟩ := p _ r
    exact ⟨_,j.depots _ _ h i (z _)⟩

end Engaged
end Still
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
