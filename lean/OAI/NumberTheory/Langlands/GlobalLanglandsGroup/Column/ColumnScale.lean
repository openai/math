module

public import OAI.NumberTheory.Langlands.MGL.Split

/-!
# Scaling geometry

Use sample columns multiplied by `D/k`, with `D` an archimedean split
scalar. Inverse scales stay in a fixed compactum.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column

open Analysis.Langlands Langlands

open Langlands.MGL Multiplicative Filter Topology _root_.NumberField

variable (n : ℕ) (F : Type) [Field F] [NumberField F]

/-- Archimedean split scalar. -/
def D (t : ℝ) : Idele F := splitUnit n F (ofAdd t)

/-- Exponent of archimedean component. -/
def degree : ℝ := (n : ℝ) * Idele.archDegree F

lemma degree_pos [NeZero n] : 0 < degree n F :=
  mul_pos (by exact_mod_cast NeZero.pos n) (by exact_mod_cast Idele.archDegree_pos F)

variable {F}

lemma D_neg (t : ℝ) : D n F (-t) = (D n F t)⁻¹ := map_inv _ _

lemma D_finite (t : ℝ) (v : FinPlace F) : (D n F t).val v.toPlace = 1 :=
  congrArg Units.val (Idele.split_finite F _ v)

lemma D_infinite (t : ℝ) (v : InfinitePlace F) :
    (D n F t).val v.toPlace = algebraMap ℝ v.Comp (Real.exp (t / degree n F)) := by
  change (Idele.split F (rpowHom (n : ℝ)⁻¹ (logEquiv.symm (ofAdd t))) v.toPlace).val = _
  rw [Idele.split_apply', Idele.archScalar_infinite, Idele.scalarAt_val, coe_rpowHom,
    coe_rpowHom, coe_logEquiv_symm_apply, ← Real.rpow_mul (Real.exp_pos _).le,
    ← Real.exp_mul, div_eq_mul_inv, degree, mul_inv]
  rfl

variable (F)

/-- Split scalar limit as t → -∞. -/
def limit : Adele F :=
  ⟨(fun
    | .finite _ => 1
    | .infinite _ => 0), Eventually.of_forall (fun
    | .finite _ => Subring.one_mem _
    | .infinite _ => Subring.zero_mem _)⟩

lemma limit_finite (v : FinPlace F) : limit F v.toPlace = 1 := rfl

lemma limit_infinite (v : InfinitePlace F) : limit F v.toPlace = 0 := rfl

lemma D_limit [NeZero n] :
    Tendsto (fun t ↦ (D n F t).val) atBot (𝓝 (limit F)) := by
  refine RestrictedProduct.tendsto ?_ (Eventually.of_forall ?_)
  · rintro (v|v)
    · change Tendsto (fun t ↦ (D n F t).val v.toPlace) _ (𝓝 1)
      simp_rw [D_finite]
      exact tendsto_const_nhds
    · change Tendsto (fun t ↦ (D n F t).val v.toPlace) _ (𝓝 (0 : v.Comp))
      simp_rw [D_infinite]
      rw [← map_zero (algebraMap ℝ v.Comp)]
      exact ((isometry_algebraMap ℝ v.Comp).continuous.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (degree_pos n F)))
  · rintro ⟨t, v|v⟩
    · change (D n F t).val v.toPlace ∈ v.toPlace.ring
      rw [D_finite]; exact Subring.one_mem _
    · trivial

def box : Set (Adele F) := {x | ∀ v, ‖x v‖ ≤ 1}

lemma compact_box : IsCompact (box F) := by
  exact RestrictedProduct.isCompact_box (V := fun v ↦ {x | ‖x‖ ≤ 1})
    (fun v ↦ by simpa [Metric.closedBall] using isCompact_closedBall (0 : v.Comp) 1)
    (Eventually.of_forall (fun
      | .finite _ => fun _ h ↦ h
      | .infinite _ => fun _ _ ↦ by trivial))

/-- Step size `r`. -/
def rate (N : ℕ) : ℝ := degree n F * Real.log N

lemma rate_nonneg [NeZero n] {N : ℕ} (hN : 2 ≤ N) : 0 ≤ rate n F N :=
  mul_nonneg (degree_pos n F).le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))

open Classical in
def natUnit (k : ℕ) : Fˣ :=
  if h : (k : F) = 0 then 1 else Units.mk0 k h

def scale (t : ℝ) (k : ℕ) : Idele F :=
  D n F t * (Idele.principal F (natUnit F k))⁻¹

lemma principal_nat {k : ℕ} (hk : 0 < k) : (Idele.principal F (natUnit F k)).val = k := by
  rw [natUnit, dite_eq_right (Nat.cast_ne_zero.mpr hk.ne'), Idele.principal_val, Units.val_mk0,
    map_natCast]

lemma nat_mul_scale (t : ℝ) {k : ℕ} (hk : 0 < k) :
    (k : Adele F) * (scale n F t k).val = (D n F t).val := by
  rw [scale, ← principal_nat F hk, ← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]

lemma inv_scale_mem [NeZero n] {N : ℕ} (hN : 2 ≤ N) (i : ℕ) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (N^i)) :
    ((scale n F (rate n F N*i) k)⁻¹).val ∈ box F := by
  obtain ⟨hk0, hk⟩ := Finset.mem_Icc.mp hk
  rw [scale, mul_inv_rev, inv_inv, ← D_neg, Units.val_mul, principal_nat F hk0]
  intro v
  rw [← Adele.eval_apply, map_mul, map_natCast, Adele.eval_apply]
  cases v with
  | finite v =>
    change ‖(k : v.Comp) * (D n F _).val v.toPlace‖ ≤ 1
    rw [D_finite, mul_one]
    exact IsUltrametricDist.norm_natCast_le_one v.Comp k
  | infinite v =>
    have he : rate n F N * i / degree n F = i * Real.log N := by
      rw [div_eq_iff (degree_pos n F).ne', rate]
      ring
    change ‖(k : v.Comp) * (D n F _).val v.toPlace‖ ≤ 1
    rw [D_infinite, neg_div, he, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by positivity), ← map_natCast (algebraMap ℝ v.Comp), ← map_mul,
      norm_algebraMap'', Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hk)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column
