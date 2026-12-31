module

public import OAI.NumberTheory.Langlands.CAT0Basic

/-! Receiving an emission can only shorten distance. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open Langlands

variable {X Y Z : Type*} [MetricSpace X] [Zero X]
  [MetricSpace Y] [CAT0 Y] [MetricSpace Z] [CAT0 Z]

/-- Two isometric embeddings, images of a ray within bounded
distance. Then the distance can only decrease along the ray. -/
private theorem outrun {f g : Y → Z} (hf : Isometry f) (hg : Isometry g)
    (h : ℝ → Y) (ray : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → s ≤ 1 →
      h (s*t) = interp (h 0) (h t) s)
    (M : ℝ) (bound : ∀ t, 0 ≤ t → dist (f (h t)) (g (h t)) ≤ M)
    (u : ℝ) (hu : 0 ≤ u) : dist (f (h u)) (g (h u)) ≤ dist (f (h 0)) (g (h 0)) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have nn : 0 ≤ M := dist_nonneg.trans (bound 0 le_rfl)
  let s := ε / (M + ε)
  have sp : 0 < s := by unfold s; positivity
  have sl : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have sm : s * M ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pos.le) sp.le).trans_eq
      (div_mul_cancel₀ ε (by positivity : M + ε ≠ 0))
  let t := u / s
  have tp : 0 ≤ t := div_nonneg hu sp.le
  rw [← show s*t = u by exact mul_div_cancel₀ _ sp.ne', ray t s tp sp.le sl,
    hf.interp, hg.interp]

  refine (dist_interp_interp_le _ _ _ _ sp.le sl).trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left dist_nonneg (by linarith)
  · exact (mul_le_mul_of_nonneg_left (bound t tp) sp.le).trans sm

variable [Zero Y]

/-- Transmit via a gate tx, which fixes the observation z. The
transmitted helper state q also has a description through a receive
gate rx, carrying q'. Heat the helper: the receive gate fixes the
ambient heating direction, and at high enough temperature it also
passes q' unchanged. -/
theorem receive (cross : X → Y → Z)
    (left : ∀ y x x', dist (cross x y) (cross x' y) = dist x x')
    (right : ∀ x, Isometry (cross x))
    {tx rx : Z → Z} (ht : Isometry tx) (hr : Isometry rx)
    (z q' : X) (q : Y)
    (fix : tx (cross z 0) = cross z 0)
    (mix : tx (cross 0 q) = rx (cross q' 0))
    (h : ℝ → Y) (ray : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → s ≤ 1 →
      h (s*t) = interp (h 0) (h t) s)
    (zero : h 0 = 0) (ambient : ∀ t, 0 ≤ t → rx (cross 0 (h t)) = cross 0 (h t))
    (u : ℝ) (hu : 0 ≤ u) (pass : rx (cross q' (h u)) = cross q' (h u)) :
    dist z q' ≤ dist (cross z 0) (cross 0 q) := by
  have bound (t) (tp : 0 ≤ t) :
      dist (cross z (h t)) (rx (cross q' (h t))) ≤ dist z 0 + dist 0 q' := by

    refine (dist_triangle _ (cross 0 (h t)) _).trans_eq ?_
    rw [left, ← ambient t tp, hr.dist_eq, left]
  have hh := outrun (right z) (hr.comp (right q')) h ray _ bound u hu
  rw [← left (h u), ← pass, ← ht.dist_eq (cross z 0) (cross 0 q), fix, mix]
  simpa only [Function.comp_apply, zero] using hh

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
