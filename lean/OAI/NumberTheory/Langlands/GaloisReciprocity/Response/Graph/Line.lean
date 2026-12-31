module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardBasic

/-!
# Rank-one graph incidences

Some consequences of the elementary graph axioms for lines.
-/

@[expose] public section

open scoped InnerProductSpace
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] {p : X}
  {b c : Bath ι p} {M : Type}

section
variable [AddCommGroup M] [Module ℂ M] (g : Graph b M)

lemma ep_eq_of_nest {n : ℕ} (v w : Fin n → M) {x y : Fin n → Vec ι}
    (hx : LinearIndependent ℂ x) (hy : LinearIndependent ℂ y)
    (h : ∀ i, ∃ c : Fin n → ℂ,
      (∑ j, c j • w j) = v i ∧ (∑ j, c j • y j) = x i) :
    g.ep v x = g.ep w y := by
  have he := g.nest v hx w hy h
  rw [pairing, g.sq v hx, g.sq w hy] at he
  exact dist_eq_zero.mp (by nlinarith)

lemma line_smul (v : M) (x : Vec ι) {c : ℂ} (hx : x ≠ 0) (hc : c ≠ 0) :
    g.line (c • v) (c • x) = g.line v x := by
  refine g.ep_eq_of_nest _ _ (linearIndependent_unique_iff.mpr (smul_ne_zero hc hx))
    (linearIndependent_unique_iff.mpr hx) (fun _ ↦ ⟨fun _ ↦ c, ?_⟩)
  simp

lemma line_dist0 (v : M) {x : Vec ι} (hx : x ≠ 0) :
    dist (g.line v x) 0 = 1 := by
  have : dist (g.line v x) 0 ^ 2 = (1 : ℕ) :=
    g.sq _ (linearIndependent_unique_iff.mpr hx)
  rw [Nat.cast_one] at this
  nlinarith [dist_nonneg (x := g.line v x) (y := 0)]

lemma line_frame_cost (v : M) {x : Vec ι} (hx : x ≠ 0) (F : Frame ι) (P Q : Point ι) :
    (g.line v x).busemann (b.pt (F • P)) (b.pt (F • Q)) =
      (g.line v (ev (star F) x)).busemann (b.pt P) (b.pt Q) :=
  g.frame _ (linearIndependent_unique_iff.mpr hx) ..

lemma nest_line_comb {n : ℕ} (v : Fin n → M) {x : Fin n → Vec ι}
    (hx : LinearIndependent ℂ x) (w : M) {y : Vec ι} (hy : y ≠ 0)
    (c : Fin n → ℂ) (hv : (∑ i, c i • v i) = w) (he : (∑ i, c i • x i) = y) :
    1 ≤ pairing (g.line w y) (g.ep v x) := by
  have hz : LinearIndependent ℂ (fun _ : Fin 1 ↦ y) := linearIndependent_unique_iff.mpr hy
  simpa [line] using g.nest (fun _ ↦ w) hz v hx (fun _ ↦ ⟨c, hv, he⟩)

lemma nest_line_index {n : ℕ} (v : Fin n → M) {x : Fin n → Vec ι}
    (hx : LinearIndependent ℂ x) (i : Fin n) :
    1 ≤ pairing (g.line (v i) (x i)) (g.ep v x) :=
  g.nest_line_comb v hx _ (hx.ne_zero i) (fun j ↦ if j = i then 1 else 0)
    (by simp [ite_smul]) (by simp [ite_smul])

end

lemma Dual.pair_line_pair [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {g : Graph b M} {h : Graph c M} (hd : g.Dual h)
    (v w : M) {x y : Vec ι} (hx : x ≠ 0) (hy : y ≠ 0)
    (ho : ⟪v, w⟫_ℂ + ⟪x, y⟫_ℂ = 0) :
    0 ≤ pairing (g.line v x) (h.line w y) :=
  hd.pair _ (linearIndependent_unique_iff.mpr hx)
    _ (linearIndependent_unique_iff.mpr hy) (fun _ _ ↦ ho)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph
