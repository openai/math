module

public import OAI.NumberTheory.Langlands.Tits.TitsTangent
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.CAT0FirstVariation
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Heating and chords

"Heating" is just `ξ.ray`.

Paper 4 heat:psi, heat:chord. Psi Lipschitz via quadrilateral
directly, avoiding first variation of psi. For the chord estimate lower bound
we apply quadrilateral too (instead of explicitly proving an auxiliary convexity
and then differentiating). See HeatingPair for heat:two.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tits

variable {X : Type*} [MetricSpace X]

def psi (ξ : Tits X) (o x : X) : ℝ :=
  √(dist x o ^ 2 + dist ξ 0 ^ 2 - 2 * ξ.busemann o x)

lemma psi_nonneg (ξ : Tits X) (o x : X) : 0 ≤ ξ.psi o x :=
  Real.sqrt_nonneg _

variable [CAT0 X]

private lemma psi_aux (ξ : Tits X) (o x : X) :
    dist (ξ.ray x 1) o ^ 2 ≤ dist x o ^ 2 + dist ξ 0 ^ 2 - 2 * ξ.busemann o x := by
  rw [busemann_comm]
  linear_combination ξ.dist_ray_sq_le x o zero_le_one

lemma psi_sq (ξ : Tits X) (o x : X) :
    ξ.psi o x ^ 2 = dist x o ^ 2 + dist ξ 0 ^ 2 - 2 * ξ.busemann o x :=
  Real.sq_sqrt ((sq_nonneg _).trans (psi_aux ..))

lemma dist_ray_le_psi (ξ : Tits X) (o x : X) :
    dist (ξ.ray x 1) o ≤ ξ.psi o x :=
  le_of_sq_le_sq (by rw [psi_sq]; exact psi_aux ..) (psi_nonneg ..)

lemma psi_le_add (ξ : Tits X) (o x y : X) :
    ξ.psi o y ≤ ξ.psi o x + dist x y := by
  have h := CAT0.quadrilateral x y o (ξ.ray x 1)
  rw [dist_comm o, dist_comm x (ξ.ray ..), dist_comm y (ξ.ray ..),
    dist_ray_base _ _ zero_le_one] at h
  refine le_of_sq_le_sq ?_ (add_nonneg (psi_nonneg ..) dist_nonneg)
  rw [add_sq, psi_sq, psi_sq, ← ξ.busemann_add o x y]
  linear_combination h + ξ.dist_ray_sq_le x y zero_le_one + 2 * dist x y * ξ.dist_ray_le_psi o x

lemma abs_psi_sub (ξ : Tits X) (o x y : X) :
    |ξ.psi o x - ξ.psi o y| ≤ dist x y := by
  exact abs_sub_le_iff.mpr ⟨by rw [dist_comm]; linarith [ξ.psi_le_add o y x],
    by linarith [ξ.psi_le_add o x y]⟩

variable {t u s : ℝ}

lemma ray_min (ξ : Tits X) (x z : X) (ht : 0 ≤ t) :
    -(t^2 * dist ξ 0 ^ 2) ≤ dist x z ^ 2 + 2*t * ξ.busemann x z := by
  linear_combination ξ.dist_ray_sq_le x z ht + sq_nonneg (dist (ξ.ray x t) z)

lemma heat_interp (ξ : Tits X) (o x y : X)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    dist (ξ.ray (interp x y s) ((1-s)*t+s*u)) (interp (ξ.ray x t) (ξ.ray y u) s) ^ 2 ≤
      2*((1-s)*t+s*u) * ((1-s)*ξ.busemann o x+s*ξ.busemann o y - ξ.busemann o (interp x y s)) := by
  have : 0 ≤ 1-s := sub_nonneg.mpr hs'
  set v := (1-s)*t+s*u
  have hv : 0 ≤ v := by unfold v; positivity
  have hd : dist (interp x y s) (interp (ξ.ray x t) (ξ.ray y u) s) ≤ v * dist ξ 0 := by
    rw [dist_comm]
    refine (dist_interp_interp_le _ _ _ _ hs hs').trans ?_
    rw [dist_ray_base _ _ ht, dist_ray_base _ _ hu]
    exact le_of_eq (by unfold v; ring)
  have hb := ξ.busemann_interp_le o (ξ.ray x t) (ξ.ray y u) hs hs'
  rw [busemann_ray' _ _ _ ht, busemann_ray' _ _ _ hu] at hb
  refine (ξ.dist_ray_sq_le _ _ hv).trans ?_
  rw [← ξ.busemann_sub o]
  unfold v at *
  linear_combination pow_le_pow_left₀ dist_nonneg hd 2 + 2*((1-s)*t+s*u) * hb

/-- Compare upper bound `dist_ray_ray_sq_le` and derivative `variation`. -/
lemma heat_chord_lower (ξ : Tits X) (x y : X) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist x y ^ 2
      - 2 * (t * pairing (ξ.tangent x) (geoLog x y) + u * pairing (ξ.tangent y) (geoLog y x))
      + (t-u)^2 * dist ξ 0 ^ 2 ≤ dist (ξ.ray x t) (ξ.ray y u) ^ 2 := by
  have h := geoLog_hinge x (ξ.ray x t) y
  have h' := geoLog_hinge y (ξ.ray y u) x
  rw [dist_comm x, dist_ray_base _ _ ht, geoLog_ray _ _ ht, pairing_dilate _ _ ht] at h
  rw [dist_comm y, dist_comm y x, dist_comm (ξ.ray ..) x, dist_ray_base _ _ hu,
    geoLog_ray _ _ hu, pairing_dilate _ _ hu] at h'
  have hq := CAT0.quadrilateral (ξ.ray x t) x (ξ.ray y u) y
  rw [dist_ray_base _ _ ht, dist_ray_base _ _ hu] at hq
  linear_combination h + h' + hq

end OAI.NumberTheory.Langlands.Tits
