module

public import OAI.NumberTheory.Langlands.IsSolar
public import OAI.NumberTheory.Langlands.BTEnergy
import OAI.NumberTheory.Langlands.BTMetric.Interval

/-!
# Properties of solar maps

Contraction of distances, with equality if and only if all mixed
gaps (across all shifts) are preserved, which is also equivalent
to preservation of all mixed joins or meets. In particular clipping
commutes relative to base points.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Set

variable {X Y : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]

theorem sqGap_le_of_mixed {x y : X} {u v : Y}
    (h : ∀ t : ℝ, 0 ≤ t → gap x (shift y t) ≤ gap u (shift v t)) :
    sqGap x y ≤ sqGap u v :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (integrableOn_gap_shift ..) (integrableOn_gap_shift ..)
      measurableSet_Ioi fun t ht => h t (le_of_lt ht)) (by norm_num)

theorem d₂_le_of_mixed {x y : X} {u v : Y}
    (h : ∀ t, gap x (shift y t) ≤ gap u (shift v t))
    (k : ∀ t, gap y (shift x t) ≤ gap v (shift u t)) :
    d₂ x y ≤ d₂ u v := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  rw [d₂_sq, d₂_sq]
  exact add_le_add (sqGap_le_of_mixed fun t _ => h t) (sqGap_le_of_mixed fun t _ => k t)

namespace IsSolar

variable {o : X} {p : Y} {f : X → Y} (h : IsSolar o p f)
include h

lemma base : f o = p := d₂_eq_zero.mp (by rw [h.norm, d₂_self])

lemma mass : BT.mass Y = BT.mass X := by
  have k := congrArg (· ^ 2) (h.norm (shift o 1))
  simpa only [h.map_shift, h.base, d₂_shift_left_sq, d₂_self, sub_self, mul_zero, add_zero,
    one_pow, mul_one, add_right_inj] using k

lemma rk_sub (x : X) : rk (f x) - rk p = rk x - rk o := by
  have k := congrArg (· ^ 2) (h.norm (shift x 1))
  rw [h.map_shift, d₂_shift_left_sq, d₂_shift_left_sq, h.mass, h.norm] at k
  linarith


lemma rk_sub_rk (x y : X) : rk (f x) - rk (f y) = rk x - rk y := by
  linarith [h.rk_sub x, h.rk_sub y]

lemma map_sup_le (x y : X) : f x ⊔ f y ≤ f (x ⊔ y) :=
  sup_le (h.monotone le_sup_left) (h.monotone le_sup_right)

lemma map_inf_le (x y : X) : f (x ⊓ y) ≤ f x ⊓ f y :=
  le_inf (h.monotone inf_le_left) (h.monotone inf_le_right)

lemma gap_le (x y : X) : gap (f x) (f y) ≤ gap x y := by
  rw [gap_eq, gap_eq, ← h.rk_sub_rk]
  exact sub_le_sub_right (rk_mono (h.map_sup_le x y)) _

lemma sqGap_le (x y : X) : sqGap (f x) (f y) ≤ sqGap x y :=
  sqGap_le_of_mixed fun t _ => h.map_shift y t ▸ h.gap_le _ _

lemma d₂_le (x y : X) : d₂ (f x) (f y) ≤ d₂ x y := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  rw [d₂_sq, d₂_sq]
  exact add_le_add (h.sqGap_le ..) (h.sqGap_le ..)

section Metric
variable [MetricSpace X] [BTMetric X] [MetricSpace Y] [BTMetric Y]

lemma lipschitz : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_d₂, dist_eq_d₂]
  exact h.d₂_le _ _

lemma continuous : Continuous f := h.lipschitz.continuous

end Metric


lemma gap_eq_iff_map_sup (x y : X) :
    gap (f x) (f y) = gap x y ↔ f (x ⊔ y) = f x ⊔ f y := by
  rw [gap_eq, gap_eq, ← h.rk_sub_rk, sub_left_inj]
  exact ⟨fun k => (eq_of_le_of_rk_ge (h.map_sup_le ..) k.ge).symm, fun k => congrArg _ k.symm⟩

lemma gap_eq_iff_map_inf (x y : X) :
    gap (f x) (f y) = gap x y ↔ f (x ⊓ y) = f x ⊓ f y := by
  rw [gap, gap, ← h.rk_sub_rk, sub_right_inj]
  exact ⟨fun k => eq_of_le_of_rk_ge (h.map_inf_le ..) k.le, fun k => congrArg _ k.symm⟩

lemma map_sup_of_d₂_eq {x y : X} (k : d₂ (f x) (f y) = d₂ x y) :
    f (x ⊔ y) = f x ⊔ f y := by
  let := BT.metricSpace X
  let := BT.metricSpace Y
  exact (BTMetric.map_inf_sup_of_dist h.monotone h.d₂_le k).2

lemma map_inf_of_d₂_eq {x y : X} (k : d₂ (f x) (f y) = d₂ x y) :
    f (x ⊓ y) = f x ⊓ f y := by
  rw [← h.gap_eq_iff_map_inf, h.gap_eq_iff_map_sup]
  exact h.map_sup_of_d₂_eq k

lemma d₂_shift_eq {x y : X} (k : d₂ (f x) (f y) = d₂ x y) (t : ℝ) :
    d₂ (f x) (f (shift y t)) = d₂ x (shift y t) := by
  apply (sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..)).mp
  rw [h.map_shift, d₂_shift_right_sq, d₂_shift_right_sq, k, h.rk_sub_rk, h.mass]

lemma d₂_eq_iff_mixed (x y : X) :
    d₂ (f x) (f y) = d₂ x y ↔ ∀ t, gap (f x) (shift (f y) t) = gap x (shift y t) := by
  constructor
  · intro k t
    rw [← h.map_shift, h.gap_eq_iff_map_sup]
    exact h.map_sup_of_d₂_eq (h.d₂_shift_eq k t)
  · intro k
    refine le_antisymm (h.d₂_le ..) (d₂_le_of_mixed (fun t => (k t).ge) ?_)
    intro t
    rw [gap_shift_right, gap_shift_right, ← h.map_shift y (-t)]
    apply ge_of_eq
    rw [h.gap_eq_iff_map_sup, sup_comm, sup_comm _ (f x), ← h.gap_eq_iff_map_sup, h.map_shift]
    exact k _

lemma gap_base (x : X) (t : ℝ) :
    gap (f x) (shift p t) = gap x (shift o t) := by
  rw [← h.base]
  exact (h.d₂_eq_iff_mixed ..).mp (by rw [h.base, h.norm]) t


lemma displacement_base (x : X) :
    displacement p (f x) = displacement o x := by
  simp only [displacement, h.gap_base]

lemma map_shift_base (t : ℝ) : f (shift o t) = shift p t := by
  rw [h.map_shift, h.base]

lemma map_sup_base (x : X) (t : ℝ) :
    f (x ⊔ shift o t) = f x ⊔ shift p t := by
  rw [← h.map_shift_base, ← h.gap_eq_iff_map_sup, h.map_shift_base, h.gap_base]

lemma map_inf_base (x : X) (t : ℝ) :
    f (x ⊓ shift o t) = f x ⊓ shift p t := by
  rw [← h.map_shift_base, ← h.gap_eq_iff_map_inf, h.map_shift_base, h.gap_base]

variable {Z : Type*} [Lattice Z] [Ranked Z] [BT Z]

lemma comp {q : Z} {g : Z → X} (hg : IsSolar q o g) :
    IsSolar q p (f ∘ g) where
  norm x := (h.norm _).trans (hg.norm x)
  map_shift x s := by simp [h.map_shift, hg.map_shift]
  monotone := h.monotone.comp hg.monotone

end OAI.NumberTheory.Langlands.IsSolar
