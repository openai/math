module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs

/-!
# Basic height consequences

`[HaveHeight.{u,v}]` yields `H.laws` in a cone pure generic system.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v} {n : I → ℝ}
  {G : LMS C} {L : I → LMS C} {R : ∀ i, G.Solar (L i)}

namespace Height

variable (H : Height G n L R)

structure Laws : Prop where
  adj_ne_top {A} (s) (z) (x : G A) : H.adj s z x ≠ ⊤
  adj_zero {A} (s) (z) : H.adj s z (0 : G A) = 0
  adj_shift {A} (s) (z) (x : G A) (t : ℝ) :
    H.adj s z (shift x t) = H.adj s z x + ↑(t * H.adjTop s z)
  adj_dilate {A} (s) (z) (x : G A) {t : ℝ} (ht : 0 ≤ t) :
    H.adj s z (dilate t x) = ↑t * H.adj s z x
  adj_act {A B} (s) (z : ∀ i, L i A) (e : Row.Iso A B) (x : G A) :
    H.adj s (fun i => (L i).act e (z i)) (G.act e x) = H.adj s z x
  adj_sum {A B} (s) (z : ∀ i, L i A) (w : ∀ i, L i B)
      (h : Row.Same A B) (x : G A) (y : G B) :
    ↑h.sum.dim * H.adj s (fun i => (L i).sum h (z i) (w i)) (G.sum h x y) =
      ↑A.dim * H.adj s z x + ↑B.dim * H.adj s w y
  adj_mul {A B} (he : H.Exact) (s) (z : ∀ i, L i A) (w : ∀ i, L i B)
      (x : G A) (y : G B) :
    H.adj s (fun i => (L i).mul (z i) (w i)) (G.mul x y) =
      H.adj s z x + H.adj s w y + ↑(rk x * H.adjTop s w + rk y * H.adjTop s z)
  adjBar_mul {A B} (he : H.Exact) (s) (z : ∀ i, L i A) (w : ∀ i, L i B)
      (x : G A) (y : G B) :
    H.adjBar s (fun i => (L i).mul (z i) (w i)) (G.mul x y) =
      H.adjBar s z x + H.adjBar s w y
  adj_usc {A} (s) (z : ∀ i, L i A) : UpperSemicontinuous (H.adj s z)
  adj_concave {A} (s) (z : ∀ i, L i A) : EGeoConcave (H.adj s z)
  concave (A) : EGeoConcave (H.d (A := A))
  add_le {A} (x y : G A) : H.d x + H.d y ≤ H.d (coneAdd x y)
  split {A} (hne : H.Neutral) {x : G A} (hx : G.Split x) : H.d x = 0
  /-- Wave-gaussian G3-support; test against any degree-zero point. -/
  support {A} (hne : H.Neutral) (hn : ∀ i, 0 < n i) (s : Finset I)
      (x : G A) {y : G A} (hy : H.d y = 0) :
    ↑(∑ i ∈ s, n i * ((R i).J x (R i y) - pairing x y)) ≤ H.h x

theorem adj_supermod {A} (s) (z : ∀ i, L i A) : Supermodular (H.adj s z) := H.ref_supermod s z

@[simp] theorem adj_empty {A} (z) (x : G A) : H.adj ∅ z x = H.d x := by simp [adj]

theorem supermod (A) : Supermodular (H.d (A := A)) := by
  intro x y
  simpa only [adj_empty] using H.adj_supermod ∅ (fun _ => 0) x y

end Height

/-- See `haveHeight` in HeightClosure. -/
class HaveHeight : Prop where
  laws {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v} {n : I → ℝ}
      {G : LMS C} [G.Cone] [G.Pure] {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      (H : Height G n L R) : H.Laws
  /-- Regularity is equivalent to the empty-place certificate condition. -/
  of_empty {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v} {n : I → ℝ}
      {G : LMS C} [G.Cone] [G.Pure] {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      (H : Height G n L R) : H.Certificates ∅ → H.Regular

theorem Height.laws [HaveHeight.{u,v}] [G.Cone] [G.Pure] (H : Height G n L R) :
    H.Laws := HaveHeight.laws H

/-- Regularity depends only on the underlying generic degree. -/
theorem HaveHeight.regular [HaveHeight.{u,v}] [G.Cone] [G.Pure]
    {I' : Type*} {n' : I' → ℝ} {L' : I' → LMS C} {R' : ∀ i, G.Solar (L' i)}
    {H : Height G n' L' R'} {H' : Height G n L R} (hr : H.Regular)
    (hd : ∀ {A} (x : G A), H.d x = H'.d x) (ht : ∀ A, H.top A = H'.top A) : H'.Regular := by
  obtain ⟨W⟩ := hr ∅
  have he {A} (z : ∀ i, L i A) (x : G A) :
      H.adjBar ∅ (fun _ => 0) x = H'.adjBar ∅ z x := by
    simp [Height.adjBar, Height.adjTop, hd, ht]
  refine of_empty H' ⟨fun _ => W.cert (fun _ => 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro A z x b hb
    exact W.get _ _ (by rwa [he z])
  · intro A z x b c h y hy
    rw [← he]
    exact W.bound h y hy
  · intro A B z x b c h e
    simpa only [LMS.act_zero] using W.act h e
  · intro A z x b c h
    simpa only [LMS.mul_zero_zero] using W.double h
  · intro A z x b c h t ht
    exact W.scale h ht

end OAI.NumberTheory.Langlands.LMS
