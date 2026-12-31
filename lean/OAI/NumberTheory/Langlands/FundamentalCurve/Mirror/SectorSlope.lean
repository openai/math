module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Gram
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Chart

/-! Sector slope. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Code
open scoped Ac Space

set_option autoImplicit false

variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X : C}


open Entangle Matrix
open scoped Matrix.Norms.Elementwise

variable [Phases] {J : Type} [Fintype J]

namespace Badge

variable (b : Badge (J → ℤ))

def slope : Test J →ₗ[ℝ] ℝ where
  toFun X := ∑ i, ∑ j, sym X 1 i j * (b.cross (MirrorData.unit i) (MirrorData.unit j) : ℝ)
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum,mul_assoc]

lemma slope_sym (X) : b.slope (sym X) = b.slope X := by simp [slope]

lemma slope_focus (X) : b.slope (focus 1 X) = b.slope X := by
  simp [slope,← focus_sym,focus_apply]

private lemma expand (x y) :
    (b.cross x y : ℝ) = ∑ i, (y i:ℝ) * (b.cross x (MirrorData.unit i) : ℝ) :=
  MirrorData.unit_expand
    ⟨⟨fun z => (b.cross x z:ℝ), by simp [cross]⟩,fun _ _ => by simp [cross_add]⟩ _

lemma slope_probe (x) : b.slope (probeB x) = b.q x := by
  rw [← b.cross_self,b.expand]
  simp [slope,probeB,probe_apply,vecMulVec_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [b.cross_symm x,b.expand (MirrorData.unit i),Finset.mul_sum]
  simp [mul_assoc]


lemma slope_mixed {κ} (h : κ 1 = 1) (x y) :
    b.slope (mixedB κ x y) = b.cross x y := by
  have hm : mixedB κ x y = (2:ℝ)⁻¹ • (probeB (x+y) - probeB x - probeB y) := by
    simp [mixedB,h,mix_polar,probeB,Pi.add_def]
  rw [hm, map_smul,map_sub,map_sub,b.slope_probe,b.slope_probe,b.slope_probe,b.q_add]
  push_cast
  rw [smul_eq_mul]; ring

lemma bound :
    ∃ c : ℤ, ∀ x, b.q x ≤ c * ∑ i, (x i)^2 := by
  use ∑ i, ∑ j, |b.cross (MirrorData.unit i) (MirrorData.unit j)|
  intro x
  rw [← Int.cast_le (R:=ℝ),← b.slope_probe]
  simp [slope,probeB,probe_apply,vecMulVec_apply,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h k : (x k:ℝ)^2 ≤ ∑ l, (x l:ℝ)^2 :=
    Finset.single_le_sum (f:=fun l => (x l:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [abs_le]
  constructor <;> nlinarith [h i,h j]

end Badge


variable [LengthComplete C] [Division] [TorsionData] [UnaryLaws]
variable [PhaseLaws] [TorsionLaws] [Random.API]

lemma Mosaic.growth (a : Mosaic (J → ℤ) X) : a.data.Growth := by
  choose c hc using fun i => (a.badge i).bound
  obtain ⟨m,hm⟩ := (Set.finite_range c).bddAbove
  let p := max m 0
  have hp : 0 ≤ (p:ℝ) := by exact_mod_cast le_max_right m 0
  refine ⟨p * rk (⊤ : Sb X), fun u hu x => ?_⟩
  have he := a.upper x (p * ∑ i, (x i)^2) u (fun i hi =>
    (hi.not_ge ((hc i x).trans <| mul_le_mul_of_nonneg_right
      ((hm ⟨i,rfl⟩).trans <| le_max_left ..) (by positivity))).elim)
  change a.data.d x u ≤ _ at he
  rw [← a.data.val_eq (hu x),EReal.coe_le_coe_iff] at he
  push_cast at he
  rw [mul_right_comm]
  exact he.trans <| mul_le_mul_of_nonneg_left (rk_mono le_top) (by positivity)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
