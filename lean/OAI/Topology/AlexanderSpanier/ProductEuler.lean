import OAI.Geometry.ExoticSphere.TangleEuler

/-!
The Euler characteristic is unchanged by taking a product with a contractible factor.
-/

/-!
## Euler additivity across a seam

If A and B are disjoint open sides, and T a seam tube, so T, T∩A and T∩B all count the same
as seam, then χ = χ(left)+χ(right)-χ(seam).
-/

namespace OAI.Topology.AlexanderSpanier.Euler

noncomputable section

open Set Function Filter _root_.Topology OAI.Geometry.Manifold.Gluing OAI.Geometry.Skein
  OAI.Geometry.Skein.TangleCategory
open TopologicalSpace AlexanderSpanier

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem prod_contractible {n : ℤ} (hx : HasEuler X n) (hy : ContractibleSpace Y) :
    HasEuler (X × Y) n :=
  hasEulerChar_of_homotopyEquiv (.prodCongr (.refl _) (ContractibleSpace.hequiv_unit Y).some.symm)
    (hasEuler_homeomorph (Homeomorph.prodPUnit X).symm hx)

theorem prod_hasEuler {n : ℤ} {A : Set X} {B : Set Y}
    (ha : HasEuler A n) (hb : ContractibleSpace B) :
    HasEuler (A ×ˢ B) n :=
  hasEuler_homeomorph (Homeomorph.Set.prod A B).symm (prod_contractible ha hb)

theorem prod_Ioo {n : ℤ} {A : Set X} (ha : HasEuler A n) {a b : ℝ} (ab : a < b) :
    HasEuler (A ×ˢ Ioo a b) n :=
  prod_hasEuler ha ((convex_Ioo a b).contractibleSpace (nonempty_Ioo.mpr ab))

theorem seam [MetrizableSpace X] {S A B T : Set X} {a b t : ℤ}
    (hs : IsLocallyClosed S) (ha : IsOpen A) (hb : IsOpen B) (ht : IsOpen T)
    (cover : S ⊆ A ∪ T ∪ B) (dj : Disjoint A B)
    (ca : HasEuler (S ∩ A : Set X) a) (cb : HasEuler (S ∩ B : Set X) b)
    (ct : HasEuler (S ∩ T : Set X) t)
    (ta : HasEuler (S ∩ T ∩ A : Set X) t) (tb : HasEuler (S ∩ T ∩ B : Set X) t) :
    HasEuler S (a+b-t) := by

  have k := ((cover_open ha ht).restrict hs).union ca ct (i := t) (by
    rw [show (S ∩ A) ∩ (S ∩ T) = S ∩ T ∩ A by grind]
    exact ta)
  rw [← inter_union_distrib_left, add_sub_cancel_right] at k
  have e : S ∩ (A ∪ T) ∩ (S ∩ B) = S ∩ T ∩ B := by
    rw [Set.disjoint_left] at dj
    grind
  have u := ((cover_open (ha.union ht) hb).restrict hs).union k cb (e.symm ▸ tb)
  rwa [← inter_union_distrib_left, inter_eq_self_of_subset_left cover] at u

theorem image_iff {f : X → Y} (hf : IsEmbedding f) {s : Set X} {n : ℤ} :
    HasEuler (f '' s) n ↔ HasEuler s n :=
  ⟨hasEuler_homeomorph (hf.homeomorphImage s).symm, hasEuler_image hf⟩

end

end OAI.Topology.AlexanderSpanier.Euler
