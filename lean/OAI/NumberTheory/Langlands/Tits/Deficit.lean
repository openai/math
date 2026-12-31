module

public import OAI.NumberTheory.Langlands.Tits.TitsTangent
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0FirstVariation
import Mathlib.Tactic.LinearCombination

/-!
# A Hadamard deficit

Take three directions at infinity ξ,η,ζ. Suppose that the Busemann
deficit bξ+bη−bζ is non-increasing when moving towards ζ; this
is an incidence condition, implied (in a complete CAT(0) space) by
pairing(ξ,ζ)+pairing(η,ζ) ≥ |ζ|², via `Tits.busemann_ray_le` in
`BusemannPairing`.

Then increase in deficit between two points is bounded by distance
times square root of `elevation` at the **terminal** point, an expression
affine in tangent pairing(ξ,η). Also, minimum points are characterized
by vanishing elevation.

Paper 8, u-markers, Hadamard deficit argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tits

open _root_.Filter Topology

variable {X : Type*} [MetricSpace X] (ξ η ζ : Tits X)

/-- Change in deficit. -/
def deficit (x y : X) : ℝ :=
  ξ.busemann x y + η.busemann x y - ζ.busemann x y

def Incident : Prop :=
  ∀ (x : X) (t : ℝ), 0 < t → deficit ξ η ζ x (ζ.ray x t) ≤ 0

def elevation (x : X) : ℝ :=
  dist ξ 0 ^ 2 + dist η 0 ^ 2 + 2 * ξ.tpair η x - dist ζ 0 ^ 2

variable [CAT0 X]

lemma deficit_add (x y z : X) :
    deficit ξ η ζ x y + deficit ξ η ζ y z = deficit ξ η ζ x z := by
  unfold deficit
  linear_combination ξ.busemann_add x y z + η.busemann_add x y z - ζ.busemann_add x y z

omit [CAT0 X] in
@[simp] lemma deficit_self (x : X) : deficit ξ η ζ x x = 0 := by simp [deficit]

lemma deficit_comm (x y : X) : deficit ξ η ζ x y = -deficit ξ η ζ y x := by
  rw [eq_neg_iff_add_eq_zero, deficit_add, deficit_self]

lemma elevation_eq (x : X) :
    elevation ξ η ζ x = dist (coneAdd (ξ.tangent x) (η.tangent x)) 0 ^ 2 - dist ζ 0 ^ 2 := by
  rw [← pairing_self (coneAdd ..), pairing_coneAdd_self, pairing_self, pairing_self,
    tangent_speed, tangent_speed, ← tpair_eq]
  rfl

variable {ξ η ζ}

private lemma estimate (h : Incident ξ η ζ) (x y : X) {t : ℝ} (ht : 0 < t) :
    2 * t * deficit ξ η ζ x y ≤ dist x y ^ 2 + t ^ 2 * elevation ξ η ζ y := by
  let w := ζ.ray x t
  let a := coneAdd (ξ.tangent y) (η.tangent y)
  have hd : deficit ξ η ζ x y ≤ pairing a (geoLog y w) + ζ.busemann y w := by
    rw [← deficit_add _ _ _ x w y, deficit_comm _ _ _ w]
    calc
      _ ≤ -deficit ξ η ζ y w := add_le_of_nonpos_left (h x t ht)
      _ ≤ _ := by
        unfold deficit a
        linear_combination ξ.busemann_hinge y w + η.busemann_hinge y w +
          pairing_coneAdd_ge (ξ.tangent y) (η.tangent y) (geoLog y w)
  have hd2 : deficit ξ η ζ x y ≤ dist a 0 * dist w y + ζ.busemann y w := by
    refine hd.trans (add_le_add_left ?_ _)
    have g := (abs_le.mp (abs_pairing_le a (geoLog y w))).2
    rwa [dist_geoLog_zero, dist_comm y w] at g
  rw [ζ.busemann_ray' y x ht.le, ζ.busemann_comm] at hd2
  rw [elevation_eq]
  linear_combination
    2 * t * hd2 + sq_nonneg (t * dist a 0 - dist w y) + ζ.dist_ray_sq_le x y ht.le

lemma Incident.elevation_nonneg (h : Incident ξ η ζ) (x : X) :
    0 ≤ elevation ξ η ζ x := by
  simpa using estimate h x x one_pos

/-- Two-point sharp deficit bound. -/
lemma Incident.deficit_le (h : Incident ξ η ζ) (x y : X) :
    deficit ξ η ζ x y ≤ dist x y * √(elevation ξ η ζ y) := by
  by_cases e : x = y
  · simp [e]
  by_contra! hd
  have h0 := h.elevation_nonneg y
  have hp := dist_pos.mpr e
  have hd0 : 0 < deficit ξ η ζ x y := lt_of_le_of_lt (by positivity) hd
  have h1 := estimate h x y (show 0 < dist x y ^ 2 / deficit ξ η ζ x y by positivity)
  field_simp at h1
  have h2 := pow_lt_pow_left₀ hd (by positivity) (show 2 ≠ 0 by decide)
  rw [mul_pow, Real.sq_sqrt h0] at h2
  linarith

lemma elevation_nonpos {p : X} (hm : ∀ x, 0 ≤ deficit ξ η ζ p x) :
    elevation ξ η ζ p ≤ 0 := by
  have ht (θ : Tits X) :
      pairing (ξ.tangent p) (θ.tangent p) + pairing (η.tangent p) (θ.tangent p) ≤
        pairing (ζ.tangent p) (θ.tangent p) := by
    have ht := ((ξ.variation_ray θ p).add (η.variation_ray θ p)).sub (ζ.variation_ray θ p)
    have h := ge_of_tendsto ht (b := 0) (by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      rw [← add_div, ← sub_div]
      exact div_nonneg (hm _) (le_of_lt ht))
    linarith
  have h1 := ht ξ
  have h2 := ht η
  rw [pairing_comm (η.tangent p), pairing_comm (ζ.tangent p)] at h1
  rw [pairing_comm (ζ.tangent p)] at h2
  have h := (add_le_add h1 h2).trans (pairing_coneAdd_ge ..)
  have d := sq_nonneg (dist (coneAdd (ξ.tangent p) (η.tangent p)) (ζ.tangent p))
  rw [dist_sq_eq, ← pairing_self (coneAdd ..), pairing_coneAdd_self, tangent_speed] at d
  rw [elevation_eq, ← pairing_self (coneAdd ..), pairing_coneAdd_self]
  linarith


lemma Incident.elevation_zero_iff (h : Incident ξ η ζ) (p : X) :
    elevation ξ η ζ p = 0 ↔ ∀ x, 0 ≤ deficit ξ η ζ p x := by
  constructor
  · intro h0 x
    have k := h.deficit_le x p
    rw [deficit_comm _ _ _ x p, h0, Real.sqrt_zero, mul_zero, neg_nonpos] at k
    exact k
  · intro hm
    exact le_antisymm (elevation_nonpos hm) (h.elevation_nonneg p)

/-- If η sees a unit offset in roughly its own direction, and ξ has low
cost at the opposite offset, then the tangent pairing is not too large. -/
lemma tpair_of_offsets {y w v : X} {ε k : ℝ}
    (hη : dist η 0 = 1)
    (hw : dist y w = 1) (hv : dist y v = 1) (hd : dist w v = 2)
    (hw' : η.busemann y w ≤ -1 + ε)
    (hv' : ξ.busemann y v ≤ k) :
    ξ.tpair η y ≤ k + √(2 * ε) * dist ξ 0 := by
  have hnear : dist (η.tangent y) (geoLog y w) ≤ √(2 * ε) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq, dist_geoLog_zero, tangent_speed, hη, hw]
    linarith only [hw', η.busemann_hinge y w]
  have hsum : 0 ≤ -pairing (ξ.tangent y) (geoLog y w) - pairing (ξ.tangent y) (geoLog y v) := by
    rw [sub_eq_add_neg, tangent]
    refine ge_of_tendsto ((first_variation ..).add (first_variation ..)) ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [← add_div, hw, hv]
    apply div_nonneg _ (by positivity)
    generalize interp y _ _ = x
    have h := dist_triangle w x v
    rw [hd, dist_comm w x] at h
    linarith only [h, sq_nonneg (dist x w - 1), sq_nonneg (dist x v - 1)]
  have h := (abs_le.mp (abs_pairing_sub_le (η.tangent y) (geoLog y w) (ξ.tangent y))).2
  rw [pairing_comm, pairing_comm (geoLog y w), tangent_speed, ← tpair_eq] at h
  linarith only [hv', hsum, h, ξ.busemann_hinge y v,
    mul_le_mul_of_nonneg_right hnear (dist_nonneg (x := ξ) (y := 0))]

/-- Deficit criterion at an asymptotic test sequence with good offsets.

Suppose we test points at distance at most linear from `p`, with deficit
value (relative to value `D` at `p`) bounded below asymptotically by zero.
If the offsets give exponentially good pairing upper bounds there, then
`D ≥ 0`. Moreover, a sharp `D` forces exact tangent pairing at `p`. -/
lemma Incident.test (h : Incident ξ η ζ) (hη : dist η 0 = 1)
    {D k C K : ℝ} {p : X} {F : ℝ → ℝ}
    (hk : dist ζ 0 ^ 2 = dist ξ 0 ^ 2 + 1 + 2 * k)
    (hC : 0 ≤ C) (hF : Tendsto F atTop (𝓝 0))
    (ht : ∀ᶠ r : ℝ in atTop, ∃ y w v : X, dist p y ≤ K * r ∧
      F r ≤ D + deficit ξ η ζ p y ∧
      dist y w = 1 ∧ dist y v = 1 ∧ dist w v = 2 ∧
      η.busemann y w ≤ -1 + C * Real.exp (2 * -r) ∧ ξ.busemann y v ≤ k) :
    0 ≤ D ∧ (D = 0 → ξ.tpair η p = k) := by
  suffices hmin : ∀ x, 0 ≤ D + deficit ξ η ζ p x by
    refine ⟨by simpa using hmin p, fun h0 ↦ ?_⟩
    have hz := (h.elevation_zero_iff p).mpr (by simpa [h0] using hmin)
    rw [elevation, hη, hk] at hz
    linarith only [hz]
  intro x
  let L := dist x p + K
  let M := 2 * √(2 * C) * dist ξ 0
  have ts : Tendsto (fun r => F r - L * √(M * (r^2 * Real.exp (-r)))) atTop (𝓝 0) := by
    simpa using hF.sub
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul M).sqrt.const_mul L)
  apply le_of_tendsto ts
  filter_upwards [ht, eventually_ge_atTop 1] with r hr h1
  obtain ⟨y, w, v, hy, hd, h₁, h₂, h₃, h₄, h₅⟩ := hr
  have ht := tpair_of_offsets hη h₁ h₂ h₃ h₄ h₅
  rw [two_mul (-r), Real.exp_add, ← sq, ← mul_assoc 2 C, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Real.exp_pos _).le] at ht
  have hm : elevation ξ η ζ y ≤ M * Real.exp (-r) := by
    rw [elevation, hη, hk]
    unfold M
    linarith only [ht]
  have hz : deficit ξ η ζ x y ≤ L * √(M * (r^2 * Real.exp (-r))) := by
    have e : 0 ≤ r := zero_le_one.trans h1
    rw [mul_left_comm M, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq e, ← mul_assoc]
    refine (h.deficit_le x y).trans (mul_le_mul_of_nonneg ?_ (Real.sqrt_le_sqrt hm)
      dist_nonneg (Real.sqrt_nonneg _))
    refine (dist_triangle x p y).trans ?_
    unfold L
    linarith only [hy, mul_le_mul_of_nonneg_left h1 (dist_nonneg (x := x) (y := p))]
  linarith only [hd, hz, deficit_add ξ η ζ p x y]

end OAI.NumberTheory.Langlands.Tits
