module

public import OAI.NumberTheory.Langlands.ReductionPack.Pack
public import OAI.NumberTheory.Langlands.AdelicHeight
public import OAI.NumberTheory.Langlands.MGL.HaarDefs
public import OAI.NumberTheory.Langlands.MGL.Arch
public import OAI.NumberTheory.Langlands.MGL.Maps

/-!
# The induction invariant for reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ReductionPack

open _root_.MeasureTheory Filter Topology
open MGL

open scoped ENNReal

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "T" => Multiplicative ℝ

def ee (x : ℝ) := ENNReal.ofReal (Real.exp x)
lemma ee_add (x y) : ee (x+y) = ee x * ee y := by
  rw [ee, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

lemma ee_mono : Monotone ee :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

def weight (p q : ℝ) (g : G) :=
  ee (q * Real.log (height g) - p * |(logDet g).toAdd|)

lemma continuous_weight (p q : ℝ) : Continuous (weight p q : G → _) :=
  ENNReal.continuous_ofReal.comp
    (((continuous_height.log (fun _ => (height_pos _).ne')).const_mul _).sub
      ((show Continuous (fun g : G => (logDet g).toAdd) from continuous_logDet).abs.const_mul _)).rexp

variable (n F) in
def Strong : Prop :=
  ∀ p : ℝ, 0 < p → ∃ K q, IsCompact K ∧ 0 < q ∧
    Pack (adelHaar n F) (fun γ x => rat γ * x) ((MGL.finite : G → _) ⁻¹' K) (weight p q)

lemma finite_split (t : T) : MGL.finite (split n F t) = 1 := by
  refine Subtype.ext (ext_eval fun v => ?_)
  change _ = eval v (1 : G)
  rw [map_one]
  cases v with
  | infinite v => exact mem_finGL.mp (MGL.finite _).property v
  | finite v => rw [eval_finite, eval_split_finite]

lemma finite_centered (g : G) : MGL.finite (centered g) = MGL.finite g := by
  rw [centered_apply, map_mul, finite_split, one_mul]

lemma log_height_nonneg (g : G) : 0 ≤ Real.log (height g) :=
  Real.log_nonneg (one_le_height _)

lemma log_height_mul (g h : G) :
    Real.log (height (g * h)) ≤ Real.log (height g) + Real.log (height h) := by
  rw [← Real.log_mul (height_pos _).ne' (height_pos _).ne']
  exact Real.log_le_log (height_pos _) (height_mul_le _ _)

lemma continuous_log_height : Continuous (fun g : G => Real.log (height g)) :=
  continuous_height.log (fun _ => (height_pos _).ne')

end OAI.NumberTheory.Langlands.ReductionPack
