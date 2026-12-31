module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Move
public import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Defs

/-!
# Tierwise unary transfer
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]
open Filter Ordinary

/-- Samples of the single-slot tests. -/
def Lot.tests (L : Lot S) (D : Vox R p C) (q : l.Quake) (n : ℕ) :
    Set (Sb (gen C (L.wire D))) :=
  L.cut D '' {P : Pose q | L.Has n P}

lemma Unary.pass {a : S.QuakeShape} {t : ℤ → S.clock.Panel → StringTag p}
    {L : Lot S} {D : Vox R p C} {y} {dc fee : ℝ} {n : ℕ}
    (u : Unary D l a t L y dc fee n)
    {b : ℝ}
    (far : ∃ᶠ j in atTop, Pass (L.tests D (a.play l (t j)) n) b (y j)) :
    Pass (L.tests D (a.play l (t 0)) n) (b + fee) (y 0) := by
  rintro _ ⟨P,hp,rfl⟩
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨j,hj,Q,hq,_,_,high⟩ := (far.and_eventually (u P hp ε he)).exists
  exact high.trans (add_le_add (add_le_add (hj _ ⟨Q,hq,rfl⟩) le_rfl) le_rfl)

lemma tests_visit {I : Type*} {y : ℕ → S.QuakeShape}
    (r : Station I l y) (A : Badges) (res : Reserve)
    (D : Vox R p C) (i : I) (j : ℕ) (ha : A.slots = {j}) (n) :
    (visit r A res i).tests D ((r.v i).quake j) n =
      r.cut D res A i '' {P | r.Allows A n i P} := by
  have hj : j ∈ A.slots := ha ▸ Finset.mem_singleton_self _
  have h (b : Badge) (hb : b ∈ A) : b.slot = j := by
    apply Finset.mem_singleton.mp
    rw [← ha]
    exact Finset.mem_image_of_mem _ hb
  have hs (k : ℕ) (hk : k ∈ A.slots) : j = k :=
    (Finset.mem_singleton.mp (ha ▸ hk)).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨P, (hp : Lot.Has _ _ _), rfl⟩
    let Q : r.poses A i := ⟨fun k => hs _ k.2 ▸ P.pair, P.offset⟩
    refine ⟨Q, ⟨?_, hp.inside⟩, (cut_visit r A res D i Q j hj h).symm⟩
    rintro ⟨k,hk⟩
    cases hs k hk
    exact hp.tier
  · rintro _ ⟨P,(hp : r.Allows ..),rfl⟩
    exact ⟨Pose.pick P j hj, (visit ..).has_pick n P j hj hp.tier hp.inside,
      cut_visit r A res D i P j hj h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
