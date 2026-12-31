module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Beta
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.Tits.TitsTangent
import OAI.NumberTheory.Langlands.Tits.BusemannPairing

/-!
# Two mild rays nearly commute
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Real _root_.Filter

variable {X : Type*} [MetricSpace X]

/-- A nearconstant reading of one ray along another. -/
def Mild (x : X) (η ξ : Tits X) (a ε : ℝ) :=
  ∀ {t}, 0 ≤ t → |beta η x (ξ.ray x t) - t*a| ≤ t*ε

variable [CAT0 X] [CompleteSpace X]
  {x : X} {ξ η : Tits X} {a ε s t : ℝ}

namespace Mild

variable (h : Mild x η ξ a ε)

include h

private lemma pair : a - ε ≤ pairing η ξ := by
  rw [← neg_le_neg_iff]
  refine le_of_tendsto (η.tendsto_pairing ξ x) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hl := (abs_le.mp (h ht.le)).1
  rw [div_le_iff₀ ht]
  unfold beta at hl
  linarith only [hl]


lemma symm : Mild x ξ η a ε := by
  have hi : η.tpair ξ x ≤ a + ε := by
    refine le_of_tendsto (η.tendsto_tpair ξ x) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hl := (abs_le.mp (h ht.le)).2
    rw [div_le_iff₀ ht]
    unfold beta at hl
    linarith only [hl]
  rw [Tits.tpair_comm] at hi
  have lo := pair h
  rw [pairing_comm] at lo
  intro t ht
  rw [beta,abs_le]
  constructor
  · linear_combination ξ.busemann_ray_le η x ht + t * lo
  · linear_combination ξ.tpair_hinge η x ht + t * hi

lemma square (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (η.ray (ξ.ray x t) s) (ξ.ray (η.ray x s) t) ^ 2 ≤ 4*ε*s*t := by
  let y := η.ray x s
  have h₁ : dist (ξ.ray x t) (ξ.ray y t) ^ 2 ≤ s^2 * dist η 0 ^ 2 := by
    unfold y
    refine (ξ.dist_ray_ray_sq_le _ _ ht ht).trans_eq ?_
    rw [dist_comm,η.dist_ray_base _ hs]; ring
  refine (η.dist_ray_sq_le _ _ hs).trans ?_
  rw [← η.busemann_sub x, ← η.busemann_add x y (ξ.ray y t),
    show η.busemann x y = _ from η.busemann_ray _ hs]
  have e := (abs_le.mp (h ht)).2
  unfold beta at e
  linear_combination h₁ + 2*s * (η.busemann_ray_le ξ y ht + t * h.pair + e)

end Mild


def TracksRay (x : X) (ξ η : Tits X) (t ε : ℝ) :=
  dist (ξ.ray x t) (η.ray x t) / t ≤ ε

namespace TracksRay

lemma weaken (h : TracksRay x ξ η t ε) (he : ε ≤ a) : TracksRay x ξ η t a :=
  le_trans h he

lemma short (h : TracksRay x ξ η t ε) (hs : 0 < s) (hle : s ≤ t) :
    TracksRay x ξ η s ε :=
  (ξ.ratio_mono η x hs hle).trans h

lemma move (h : TracksRay x ξ η t ε) (ht : 0 < t) (y : X) :
    TracksRay y ξ η t (ε + 2*dist x y/t) := by
  rw [dist_comm, two_mul]
  exact (ξ.ratio_base_le η y y x x ht).trans (add_le_add h le_rfl)

lemma trans {ζ : Tits X} (h : TracksRay x ξ η t ε) (g : TracksRay x η ζ t a)
    (ht : 0 < t) : TracksRay x ξ ζ t (ε+a) := by
  apply le_trans _ (add_le_add h g)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) ht.le

lemma cost (h : TracksRay x ξ η t ε) (ht : 0 < t) (y : X) :
    |beta ξ x y - beta η x y| ≤ dist x y * ε + dist x y ^ 2 / t := by
  refine (abs_sub_le _ (response (η.ray x t) t x y) _).trans ?_
  rw [abs_sub_comm (response ..)]
  refine (add_le_add (beta_near_response _ _ _ _ ht) (beta_near_response _ _ _ _ ht)).trans ?_
  rw [dist_self]
  unfold TracksRay at h
  linear_combination dist x y * h

end TracksRay

/-- Calibrated heater η turns ray ξ into ray ζ to measurement tolerance.
Stated through symmetric readings and heat in the tilted base. -/
structure Reheat (x : X) (η ξ ζ : Tits X) (p ε : ℝ) : Prop where
  reads : Mild x η ξ p (ε^2)
  at_time {t : ℝ} : 0 < t →
    dist (η.ray (ξ.ray x t) t) (ζ.ray (η.ray x t) t) ≤ ε*t

lemma Reheat.tracks {ζ : Tits X} (r : Reheat x η ξ ζ a ε) (ht : 0 < t) :
    TracksRay (η.ray x t) ξ ζ t (3*ε) := by
  have h := r.at_time ht
  unfold TracksRay
  rw [div_le_iff₀ ht]
  refine (dist_triangle _ (η.ray (ξ.ray x t) t) _).trans ?_
  have e : dist (η.ray (ξ.ray x t) t) (ξ.ray (η.ray x t) t) ≤ 2*(ε*t) := by
    apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) (dist_nonneg.trans h))).mp
    exact (Mild.square r.reads ht.le ht.le).trans_eq (by ring)
  rw [dist_comm]
  linarith only [e,h]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
