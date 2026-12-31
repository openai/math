module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tube

/-!
# Approximation on the arithmetic tube

The functions that play the role of analytic functions: those
uniformly approximable on points of depth `≥ c` (fixed!) by
polynomials in sufficiently high finite models.

Approximation in a model is tested for *all* possible representative
coordinates of a point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Polynomial Filter

variable {p : ℕ} [Fact p.Prime]

section UltraEstimates

variable {K : Type} [NormedRing K] [IsUltrametricDist K] {a b a' b' : K} {r : ℝ}

lemma chain {c : K} (h : dist a b ≤ r) (h' : dist b c ≤ r) : dist a c ≤ r :=
  (dist_triangle_max _ _ _).trans (max_le h h')

lemma norm_chain (h : dist a b ≤ r) (h' : ‖a‖ ≤ r) : ‖b‖ ≤ r := by
  rw [← dist_zero_left] at h' ⊢
  exact chain h' h

lemma chain_add (h : dist a a' ≤ r) (h' : dist b b' ≤ r) :
    dist (a + b) (a' + b') ≤ r :=
  chain ((dist_add_right _ _ _).trans_le h) ((dist_add_left _ _ _).trans_le h')

lemma chain_mul {A : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) (h : dist a a' ≤ r)
    (h' : dist b b' ≤ r) (hr : r ≤ A) :
    dist (a * b) (a' * b') ≤ r * A := by
  have hr0 := dist_nonneg.trans h
  apply chain (b := a' * b)
  · rw [dist_eq_norm, ← sub_mul]
    refine (norm_mul_le ..).trans (mul_le_mul ?_ hb (norm_nonneg _) hr0)
    rwa [← dist_eq_norm]
  · rw [dist_eq_norm, ← mul_sub, mul_comm r]
    refine (norm_mul_le ..).trans
      (mul_le_mul (norm_chain (h.trans hr) ha) ?_ (norm_nonneg _) (hr0.trans hr))
    rwa [← dist_eq_norm]

end UltraEstimates

/-- Uniform approximability. For convenience we impose boundedness
globally, even on heights less than `c` where we don't require
approximation. -/
structure Approx (c : ℕ) (f : Tube p → Cp p) : Prop where
  bounded : ∃ A : ℝ, ∀ y, ‖f y‖ ≤ A
  approx (ε : ℝ) (he : 0 < ε) : ∀ᶠ m : Model p in atTop,
    ∃ P : (Cp p)[X], ∀ y : Tube p, c ≤ y.h → ∀ v, y.Fits m v → dist (f y) (P.eval v) ≤ ε

variable {c : ℕ} {f g : Tube p → Cp p}

lemma Approx.mono (hf : Approx c f) {d} (hd : c ≤ d) : Approx d f := by
  refine ⟨hf.bounded, fun ε he => ?_⟩
  filter_upwards [hf.approx ε he] with _ ⟨P, hP⟩
  exact ⟨P, fun y hy => hP y (hd.trans hy)⟩

lemma approx_const (x : Cp p) : Approx c (fun _ => x) :=
  ⟨⟨‖x‖, fun _ => le_rfl⟩, fun _ he => Eventually.of_forall fun _ =>
    ⟨C x, fun _ _ _ _ => by simpa using he.le⟩⟩

lemma Approx.neg (hf : Approx c f) : Approx c (-f) := by
  obtain ⟨A, hA⟩ := hf.bounded
  refine ⟨⟨A, fun y => (norm_neg _).trans_le (hA y)⟩, fun ε he => ?_⟩
  filter_upwards [hf.approx ε he] with _ ⟨P, hP⟩
  exact ⟨-P, fun y hy v hv => by simpa using hP y hy v hv⟩

lemma Approx.add (hf : Approx c f) (hg : Approx c g) : Approx c (f + g) := by
  obtain ⟨A, hA⟩ := hf.bounded
  obtain ⟨B, hB⟩ := hg.bounded
  refine ⟨⟨_, fun y => (norm_add_le ..).trans (add_le_add (hA y) (hB y))⟩,
    fun ε he => ?_⟩
  filter_upwards [hf.approx ε he, hg.approx ε he] with _ ⟨P, hP⟩ ⟨Q, hQ⟩
  refine ⟨P + Q, fun y hy v hv => ?_⟩
  rw [eval_add]
  exact chain_add (hP y hy v hv) (hQ y hy v hv)

lemma Approx.mul (hf : Approx c f) (hg : Approx c g) : Approx c (f * g) := by
  obtain ⟨A, hA⟩ := hf.bounded
  obtain ⟨B, hB⟩ := hg.bounded
  let D := max (max A B) 1
  have hd : 0 < D := lt_max_of_lt_right zero_lt_one
  have hf' y : ‖f y‖ ≤ D := le_max_of_le_left (le_max_of_le_left (hA y))
  have hg' y : ‖g y‖ ≤ D := le_max_of_le_left (le_max_of_le_right (hB y))
  refine ⟨⟨_, fun y => (norm_mul_le ..).trans
    (mul_le_mul (hf' y) (hg' y) (norm_nonneg _) hd.le)⟩, fun ε he => ?_⟩
  have hr := lt_min (div_pos he hd) hd
  filter_upwards [hf.approx _ hr, hg.approx _ hr] with _ ⟨P, hP⟩ ⟨Q, hQ⟩
  refine ⟨P * Q, fun y hy v hv => ?_⟩
  rw [eval_mul]
  exact (chain_mul (hf' y) (hg' y) (hP y hy v hv) (hQ y hy v hv)
    (min_le_right ..)).trans ((le_div_iff₀ hd).mp (min_le_left ..))

lemma Approx.pow (hf : Approx c f) (n : ℕ) : Approx c (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact approx_const 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma approx_sum {ι : Type} (s : Finset ι) (f : ι → Tube p → Cp p)
    (hf : ∀ i, Approx c (f i)) : Approx c (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_const (c := c) (0 : Cp p)
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i).add ih

lemma approx_of_uniform
    (h : ∀ ε > (0 : ℝ), ∃ g, Approx c g ∧ ∀ y, dist (f y) (g y) ≤ ε) :
    Approx c f := by
  constructor
  · obtain ⟨g, hg, he⟩ := h 1 zero_lt_one
    obtain ⟨A, hA⟩ := hg.bounded
    exact ⟨max 1 A, fun y => norm_chain
      (le_max_of_le_left ((dist_comm ..).trans_le (he y))) (le_max_of_le_right (hA y))⟩
  · intro ε he
    obtain ⟨g, hg, he'⟩ := h ε he
    filter_upwards [hg.approx ε he] with _ ⟨P, hP⟩
    exact ⟨P, fun y hy v hv => chain (he' y) (hP y hy v hv)⟩

lemma Approx.finite_family {ι : Type} [Finite ι] (f : ι → Tube p → Cp p)
    (hf : ∀ i, Approx c (f i))
    (ε : ι → ℝ) (he : ∀ i, 0 < ε i) :
    ∀ᶠ m : Model p in atTop,
      ∃ P : ι → (Cp p)[X], ∀ y : Tube p, c ≤ y.h → ∀ v, y.Fits m v →
        ∀ i, dist (f i y) ((P i).eval v) ≤ ε i := by
  filter_upwards [eventually_all.mpr fun i => (hf i).approx _ (he i)] with _ h
  choose P hP using h
  exact ⟨P, fun y hy v hv i => hP i y hy v hv⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
