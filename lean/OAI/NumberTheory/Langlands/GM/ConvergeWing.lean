module

public import OAI.NumberTheory.Langlands.GM.WingTri

/-!
# Contraction by peak torus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}


open Filter Topology

def beacon (G : Subgroup Aˣ) : Tor G := expTor (htOf (summit G))

lemma beacon_apply (w : Weight G) : beacon G w = Complex.exp (high w) := rfl

lemma beacon_ratio (h : high α < high β) : ‖beacon G α / beacon G β‖ < 1 := by
  simp [beacon_apply, Complex.norm_exp, div_lt_one (Real.exp_pos _), h]

variable {a : (Matrix ι ι ℂ)ˣ}

open scoped Matrix.Norms.Operator in
lemma converge_tri (t : Tor G)
    (ha : Pattern (fun i j => ‖t (eps G i) / t (eps G j)‖ < 1) (a.val - 1)) :
    Tendsto (fun n : ℕ => torPoint (t^n) * a * (torPoint (t^n))⁻¹) atTop (𝓝 1) := by
  apply Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [Function.comp_apply, Units.val_mul, ← map_inv, val_torPoint, mul_diagonal,
    diagonal_mul, AddChar.inv_apply', AddChar.pow_apply, Units.val_one]
  have e (n : ℕ) : t (eps G i)^n * a.val i j * (t (eps G j)^n)⁻¹ =
      (t (eps G i) / t (eps G j))^n * a.val i j := by rw [div_pow]; ring
  simp only [e]
  by_cases h : i = j
  · subst j
    have he := ha.diag_one i (by simp [div_self (tor_ne _ _)])
    simp [he,div_self (tor_ne _ _)]
  rw [one_apply_ne h]
  by_cases hj : a.val i j = 0
  · simp [hj]
  have hn := ha i j (by simpa [one_apply, h])
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).mul_const (a.val i j)

def arc (G : Subgroup Aˣ) (n : ℕ) := torPoint (beacon G ^ n)

lemma converge_down (ha : a ∈ DownWing G) :
    Tendsto (fun n => arc G n * a * (arc G n)⁻¹) atTop (𝓝 1) :=
  converge_tri _ ((down_tri ha).mono fun _ _ => beacon_ratio)

lemma converge_up (ha : a ∈ UpWing G) :
    Tendsto (fun n => (arc G n)⁻¹ * a * arc G n) atTop (𝓝 1) := by
  have h := converge_tri (beacon G)⁻¹ ((up_tri ha).mono fun i j e => by
    rw [AddChar.inv_apply', AddChar.inv_apply', inv_div_inv]
    exact beacon_ratio e)
  simpa only [arc, inv_pow, map_inv, inv_inv] using h
