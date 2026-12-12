module

public import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCup

/-!
# Cup product by an ordinary class defined near the support

If `s` and `U` are open and cover `X`, then `H^*(X,s)` carries an
action by `H^*(U)` via excision and relative cup product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

variable {X Y U V : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V]
  {s : Set X} {t : Set Y}
  {R : Type} {i j k : ℤ}

section

variable [Ring R]

lemma πH_subPull (f : C(X, Y)) (hf : MapsTo f s t) (x : subH R t i) :
    πH R (subVal s) i (subPull R f hf i x) = pullH R f i (πH R (subVal t) i x) :=
  πH_relPullH R (subVal s) (subVal t) f (subMap f hf) rfl x

lemma subPull_δH (f : C(X, Y)) (hf : MapsTo f s t) (h : i+1=j) (x : cohom R t i) :
    subPull R f hf j (δH R (subVal t) h x) = δH R (subVal s) h (pullH R (subMap f hf) i x) :=
  relPullH_δH _ _ _ _ _ _ _ _

variable (R) in
lemma πH_isEmpty (u : C(X, Y)) [IsEmpty X] (i : ℤ) :
    Function.Bijective (πH R u i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨a,rfl⟩ := (exact_δH_πH R u (sub_add_cancel i 1) x).mp hx
    rw [Subsingleton.elim a 0, map_zero]
  · intro x
    exact (exact_πH_pullH R u i x).mp (Subsingleton.elim ..)

end

section

variable [CommRing R]

lemma subPull_relCupLeftH (f : C(X, Y)) (hf : MapsTo f s t)
    (h : i+j=k) (x : subH R t i) (y : cohom R Y j) :
    subPull R f hf k (relCupLeftH h x y) =
      relCupLeftH h (subPull R f hf i x) (pullH R f j y) :=
  relPullH_relCupLeftH ..

lemma subPull_relCupRightH (f : C(X, Y)) (hf : MapsTo f s t)
    (h : i+j=k) (x : cohom R Y i) (y : subH R t j) :
    subPull R f hf k (relCupRightH h x y) =
      relCupRightH h (pullH R f i x) (subPull R f hf j y) :=
  relPullH_relCupRightH ..

end

/-- Neighborhood of the closed support complementing `s`. -/
structure NearSupp (s : Set X) (u : C(U, X)) : Prop where
  isOpen : IsOpen s
  embed : IsOpenEmbedding u
  cover : sᶜ ⊆ range u

namespace NearSupp

lemma of_subset {t : Set X} (hs : IsOpen s) (ht : IsOpen t) (h : sᶜ ⊆ t) :
    NearSupp s (subVal t) :=
  ⟨hs, ht.isOpenEmbedding_subtypeVal, fun x hx => ⟨⟨x,h hx⟩,rfl⟩⟩

variable {u : C(U, X)} (hu : NearSupp s u)

section

variable (R) [Ring R]

include hu in
lemma bijective (i : ℤ) :
    Function.Bijective (subPull R u (mapsTo_preimage u s) i) :=
  subPull_bijective_interior R u _ rfl hu.embed.isEmbedding (fun x => by
    rw [hu.isOpen.interior_eq, hu.embed.isOpen_range.interior_eq]
    exact (em (x ∈ s)).imp_right (fun hx => hu.cover hx)) i

/-- Excision of an open neighborhood. -/
def equiv (hu : NearSupp s u) (i : ℤ) : subH R s i ≃ₗ[R] subH R (u ⁻¹' s) i :=
  LinearEquiv.ofBijective _ (hu.bijective R i)

lemma equiv_apply (x : subH R s i) : hu.equiv R i x = subPull R u (mapsTo_preimage u s) i x :=
  rfl

end

variable [CommRing R]

/-- Cup product with an ordinary class defined on a neighborhood. -/
def cup (hu : NearSupp s u) (h : i+j=k) :
    cohom R U i →ₗ[R] subH R s j →ₗ[R] subH R s k :=
  LinearMap.mk₂ R (fun x y => (hu.equiv R k).symm (relCupRightH h x (hu.equiv R j y)))
    (by simp) (by simp) (by simp) (by simp)

lemma cup_spec (h : i+j=k) (x : cohom R U i) (y : subH R s j) :
    subPull R u (mapsTo_preimage u s) k (hu.cup h x y) =
      relCupRightH h x (subPull R u (mapsTo_preimage u s) j y) :=
  (hu.equiv R k).apply_symm_apply _

lemma cup_pullH (h : i+j=k) (x : cohom R X i) (y : subH R s j) :
    hu.cup h (pullH R u i x) y = relCupRightH h x y := by
  apply (hu.bijective R k).1
  rw [cup_spec, subPull_relCupRightH]

lemma subPull_cup_of_factor (f : C(Y, X)) (hf : MapsTo f t s)
    (g : C(Y, U)) (hg : u.comp g = f)
    (h : i+j=k) (x : cohom R U i) (y : subH R s j) :
    subPull R f hf k (hu.cup h x y) =
      relCupRightH h (pullH R g i x) (subPull R f hf j y) := by
  subst f
  have hg : MapsTo g t (u ⁻¹' s) := hf
  rw [← subPull_comp_apply R g hg u (mapsTo_preimage u s), cup_spec,
    subPull_relCupRightH, subPull_comp_apply]

lemma subPull_cup {v : C(V, Y)} (hv : NearSupp t v)
    (f : C(Y, X)) (hf : MapsTo f t s) (g : C(V, U)) (hg : u.comp g = f.comp v)
    (h : i+j=k) (x : cohom R U i) (y : subH R s j) :
    subPull R f hf k (hu.cup h x y) = hv.cup h (pullH R g i x) (subPull R f hf j y) := by
  apply (hv.bijective R k).1
  rw [cup_spec, subPull_comp_apply, subPull_comp_apply, subPull_cup_of_factor _ _ _ g hg]

end NearSupp

end OAI.NumberTheory.Transcendence.Betti
