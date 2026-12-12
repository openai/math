module

public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
import OAI.NumberTheory.Transcendence.Geo.Betti.Triple

/-! # Triple sequence for subsets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Set Topology

variable {X Y Z D E : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace D] [TopologicalSpace E] (R : Type) [Ring R] {i j : ℤ}
  {s : Set X} {t : Set Y} {u : Set Z}

/-- Boundary in the triple associated to two nested subsets `b ⊆ s`.
The formula makes sense even without containment. -/
def subBoundary (s b : Set X) (h : i+1=j) :
    subH R ((subVal s) ⁻¹' b) i →ₗ[R] subH R s j :=
  δH R (subVal s) h ∘ₗ πH R (subVal _) i

variable {b : Set X} {c : Set Y}

set_option backward.isDefEq.respectTransparency false in
lemma subPull_subBoundary (h : i+1=j) (f : C(X, Y))
    (hs : MapsTo f s t) (hb : MapsTo f b c)
    (x : subH R ((subVal t) ⁻¹' c) i) :
    subPull R f hs j (subBoundary R t c h x) =
      subBoundary R s b h
        (subPull R (s := subVal s ⁻¹' b) (subMap f hs) (fun _ hy => hb hy) i x) := by
  simp only [subPull_def, subBoundary, LinearMap.comp_apply, relPullH_δH, πH_relPullH]

variable (p : b ⊆ s)

private abbrev inc (p : b ⊆ s) : C(b, s) := subMap (.id _) p

private def cmp (p : b ⊆ s) (i : ℤ) :
    subH R ((subVal s) ⁻¹' b) i ≃ₗ[R] relCohom R (inc p) i :=
  subEquiv R _ _ (.inclusion p)
    (by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact y.2
      · exact fun hx => ⟨⟨x.1,hx⟩, rfl⟩) i

set_option backward.isDefEq.respectTransparency false in
private lemma cmp_pull (x : subH R b i) :
    cmp R p i (subPull R (subVal s) (mapsTo_preimage _ b) i x) =
      relPullH R (inc p) (subVal b) (subVal s) (.id _) rfl i x := by
  rw [cmp, subEquiv_apply, subPull_def, relPullH_comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma boundary_cmp (h : i+1=j) (x : subH R ((subVal s) ⁻¹' b) i) :
    subBoundary R s b h x =
      (δH R (subVal s) h ∘ₗ πH R (inc p) i) (cmp R p i x) := by
  rw [LinearMap.comp_apply, cmp, subEquiv_apply, πH_relPullH, pullH_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma exact_subBoundary_subForget (h : i+1=j) :
    Function.Exact (subBoundary R s b h) (subForget R p j) := by
  intro x
  rw [subForget, subPull_def]
  rw [exact_boundary_relPull R (inc p) (subVal s) (subVal b) rfl h x]
  simp only [mem_range, (cmp R p i).surjective.exists, ← boundary_cmp]

lemma exact_subForget_subPull (i : ℤ) :
    Function.Exact (subForget R p i) (subPull R (subVal s) (mapsTo_preimage _ b) i) := by
  intro x
  rw [← (cmp R p i).map_eq_zero_iff, cmp_pull]
  exact exact_relPull_relPull R (inc p) (subVal s) (subVal b) rfl i x

include p in
lemma exact_subPull_subBoundary (h : i+1=j) :
    Function.Exact (subPull R (subVal s) (mapsTo_preimage _ b) i) (subBoundary R s b h) := by
  intro x
  rw [boundary_cmp R p, exact_relPull_boundary R (inc p) (subVal s) (subVal b) rfl h]
  simp only [mem_range, ← cmp_pull, EmbeddingLike.apply_eq_iff_eq]

end OAI.NumberTheory.Transcendence.Betti
