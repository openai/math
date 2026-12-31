module

import OAI.Algebra.Langlands.DescSL
public import OAI.NumberTheory.Langlands.LatticeModifications.BSSpace
public import OAI.NumberTheory.Langlands.AG.FlagB.Recursion
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Transport of grade bundles through a map respecting the two adjacent submodules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto

open Algebra.Langlands
open AG CategoryTheory

variable {k : Type} [CommRing k]

open QC

variable {X Y : Space k}

lemma quotient_match {E D D' : QC Y} (q : E ⟶ D) (q' : E ⟶ D')
    (surj : ∀ ⦃A⦄ (y : Y A), Function.Surjective (q.app y))
    (surj' : ∀ ⦃A⦄ (y : Y A), Function.Surjective (q'.app y))
    (ker : ∀ ⦃A⦄ (y : Y A) x, q.app y x = 0 ↔ q'.app y x = 0) :
    Nonempty (D ≅ D') := by
  let f {A} (y : Y A) := descLinear (p := q.appL y) (surj y) (q'.appL y)
    (fun _ => (ker y _).mp)
  have e {A} (y : Y A) x : f y (q.app y x) = q'.app y x := descLinear_apply ..
  let g : D ⟶ D' := QC.Hom.mk' f (by
    intro A B x y φ h v
    obtain ⟨u,rfl⟩ := surj x v
    rw [← q.naturality, e, e, q'.naturality])
  have : IsIso g := isIso_of_app_bijective g (by
    intro A y
    change Function.Bijective (f y)
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨u,rfl⟩ := surj y x
      rwa [ker, ← e]
    · intro x
      obtain ⟨u,rfl⟩ := surj' y x
      exact ⟨_, e y u⟩)
  exact ⟨asIso g⟩

open FlagB

variable {m : ℕ} {w : Fin m → ℕ} {M : QC X}

lemma q_zero {A} (i : Fin m) (x : FlagB M w A) (u) :
    (q M w i).app x u = 0 ↔ u.val ∈ x.2.F i.succ := by
  change ((FlagPoint.grade x.2 i).kernel.mkQ) u = 0 ↔ _
  erw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  rfl

lemma grade_match (c : Y ⟶ FlagB M w) (i : Fin m) {E D : QC Y}
    (f : E ⟶ (pull (c ≫ FlagB.π M w)).obj M) (g : E ⟶ D)
    (image : ∀ ⦃A⦄ (y : Y A) u,
        u ∈ (c.app y).2.F i.castSucc ↔ u ∈ Set.range (f.app y))
    (surj : ∀ ⦃A⦄ (y : Y A), Function.Surjective (g.app y))
    (exact : ∀ ⦃A⦄ (y : Y A) u,
        g.app y u = 0 ↔ f.app y u ∈ (c.app y).2.F i.succ) :
    Nonempty (D ≅ (pull c).obj (Gr M w i)) := by
  let f' : E ⟶ (pull c).obj (F M w i.castSucc) := QC.Hom.mk'
    (fun y => LinearMap.codRestrict ((c.app y).2.F _) (f.appL y)
      (fun _ => (image y _).mpr ⟨_,rfl⟩))
    (fun _ _ _ => Subtype.ext (f.naturality ..))
  refine quotient_match g (f' ≫ (pull c).map (q M w i)) surj ?_ ?_
  · intro A y
    refine Function.Surjective.comp (surjective_q M w i (c.app y)) (f := f'.app y) ?_
    intro v
    obtain ⟨u, hu⟩ := (image y _).mp v.property
    exact ⟨u, Subtype.ext hu⟩
  · intro A y u
    exact (exact y u).trans (q_zero i (c.app y) (f'.app y u)).symm

variable (M) (w : Fin (m+1) → ℕ)

abbrev tailProj := FlagB.π (Grass.K M (w 0)) (Fin.tail w)

lemma grade_cons_zero :
    Nonempty ((pull (tailProj M w)).obj (Grass.Q M (w 0)) ≅
      (pull (cons M w)).obj (Gr M w 0)) := by
  refine grade_match (cons M w) 0 (𝟙 _)
    ((pull (tailProj M w)).map (Grass.q M (w 0))) ?_
    (fun _ y => Grass.surjective_q_app y.1) ?_
  · intro A y u
    exact iff_of_true trivial ⟨u,rfl⟩
  · intro A y u
    change y.1.pt.kernel.mkQ u = 0 ↔
      u ∈ (FlagPoint.cons w y.1.pt y.2).head.kernel
    erw [FlagPoint.head_cons, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    rfl

lemma grade_cons_succ (i : Fin m) :
    Nonempty (Gr (Grass.K M (w 0)) (Fin.tail w) i ≅
      (pull (cons M w)).obj (Gr M w i.succ)) := by
  refine grade_match _ _
    (ι _ _ i.castSucc ≫ (pull (tailProj M w)).map (Grass.ι M (w 0)))
    (q _ _ i) ?_ (fun _ y => surjective_q _ _ i y) ?_
  · intro A y u
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,rfl⟩
    · rintro ⟨⟨v,hv⟩,rfl⟩
      exact ⟨v,hv,rfl⟩
  · intro A y u
    rw [q_zero]
    exact ⟨fun h => ⟨_,h,rfl⟩, by
      rintro ⟨v,hv,e⟩; rwa [← show v = u.val from Subtype.ext e]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
