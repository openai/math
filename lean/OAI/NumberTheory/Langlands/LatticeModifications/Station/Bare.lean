module

public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Unison

/-! # Empty word capsule -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station
open scoped Ac

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

section
variable {I : Type u} (r : Station I l y)

@[expose] public def bare (i : I) : r.poses ∅ i where
  pair k := by exfalso; rcases k with ⟨_,hk⟩; simp [Badges.slots] at hk
  offset _ := 1

public lemma home_nil (U : UFrame I) : r.Home U ∅ = Set.univ := by
  refine Set.eq_univ_of_forall fun x => mem_home.mpr
    ⟨0,.of_forall fun z => ⟨⟨fun k => ?_,fun _ h => ?_⟩,fun k => ?_⟩⟩
  · exfalso; rcases k with ⟨_,hk⟩; simp [Badges.slots] at hk
  · simp at h
  · exfalso; rcases k with ⟨_,hk⟩; simp [Badges.slots] at hk
end

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [U.CI]
  {K : LabelKit} {R : RateAtlas K}
  (r : Station I l y) (D : ∀ i, Vox R p (C i)) (q : Gears) (P : Reserve)

public lemma shelf_bare (hD : ∀ i, (D i).RankLaw)
    (h : (r.capsule D q P ∅).Valid U) (v : Viewport U) :
    ((r.capsule D q P ∅).dialTone h v).Shelf (r.Home U ∅) (r.s0.wage r.x P ∅) := by
  have wage : r.s0.wage r.x P ∅ = 1 := by
    simp [Schedule.wage,Badges.slots,Schedule.sigma,Schedule.vol,Schedule.weight]
  rw [wage,r.home_nil]
  refine Capsule.shelf_unison _ h v r.bare ?_ ?_
  · intro i y
    apply (D i).weave.tuck_congr
    rintro ⟨b,n⟩ e
    exact (Finset.notMem_empty _ (Badges.mem_withZoom.mp e).1).elim
  · intro i
    change rk (r.cut _ _ _ _ _) = _
    rw [r.cut_prod _ _ i (hD i)]
    simp [capsule,Reserve.unit,Reserve.mass,Badges.mass,Badges.unit,Badges.slots]

end OAI.NumberTheory.Langlands.LatticeModifications.Station
