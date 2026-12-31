module

public import OAI.NumberTheory.Langlands.RS.EisensteinAPI
public import OAI.NumberTheory.Langlands.RS.Poincare
import OAI.NumberTheory.Langlands.RS.Plucker
import OAI.NumberTheory.Langlands.HeightSum
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.BlockSize
import OAI.NumberTheory.Langlands.ProductFormula

/-!
# Binary Eisenstein absolute convergence via Plücker coordinates

For a rational coset use affine height of its normalized Plücker
vector; from Iwasawa this is bounded by the inducing character times
a polynomial in group height. This uses the value 1 in a pivot
coordinate. The pivot choice needn't be invariant (nor continuous).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

namespace Eis

open GroupTheory.Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
local notation "G" => MGL n (Adele F)

section

variable (s : Blocks n Bool)

private lemma plucker_bound {K : Type} [NontriviallyNormedField K] [LocalFld K]
    (g : MGL n K) (j) : ‖plucker s g j‖ ≤ groupSize g ^ s.size false := by
  by_cases h : Function.Injective j
  · rw [plucker]
    refine (norm_det_le_prod_rowSize _).trans ?_
    calc
      _ ≤ ∏ _i : Fin (s.size false), groupSize g := by
        refine Finset.prod_le_prod₀ (fun _ _ => rowSize_nonneg _) (fun i _ => ?_)
        exact (rowSize_comp_le (g.val (s.coord false i)) h).trans
          ((rowSize_le_opSize _ _).trans (opSize_le_groupSize g))
      _ = _ := by simp
  · obtain ⟨i,k,eq,ne⟩ := Function.not_injective_iff.mp h
    rw [plucker, Matrix.det_zero_of_column_eq ne, norm_zero]
    · exact pow_nonneg ((one_le_groupSize _).trans' zero_le_one) _
    · simp [eq]

private lemma plucker_height (g : G) :
    Adele.vecHeight (plucker s g) ≤ height g ^ s.size false := by
  refine (Adele.placeProd_vecHeight _).le ((placeProd_height _).pow _) fun v => ?_
  refine vecSize_le _ (one_le_pow₀ (one_le_groupSize _)) (fun j => ?_)
  change ‖(Adele.eval v).toRingHom (plucker s g j)‖ ≤ _
  rw [← plucker_map]
  exact plucker_bound s (eval v g) j

private abbrev size (γ : MGL n F) : ℝ :=
  Adele.vecHeight (fun j => algebraMap F (Adele F) (flagCoords s γ j))

private lemma flag_height (γ : MGL n F) (g : G) (p : s.lower (Adele F)) (k : adelK n F)
    (h : rat γ * g = p.val * k.val) :
    size s γ ≤ detNorm (s.lowerProj p false) * height g ^ s.size false := by
  let t := Idele.principal F (pivotVal s γ)⁻¹ * MGL.det (s.lowerProj p false)
  let y := plucker s (k.val * g⁻¹)
  have eq : (fun j => algebraMap F (Adele F) (flagCoords s γ j)) = t.val • y := by
    funext j
    rw [flagCoords, map_mul, ← plucker_map]
    change _ * plucker s (rat γ) j = _
    rw [show rat γ = p.val * (k.val * g⁻¹) by rw [← mul_assoc, ← h, mul_inv_cancel_right],
      plucker_lower_mul, ← mul_assoc]
    rw [← Units.val_inv_eq_inv_val]
    rfl
  have pivot_eq : t.val * y (pivot s γ) = 1 := by
    calc
      _ = _ := (congrFun eq (pivot s γ)).symm
      _ = _ := by rw [flagCoords_pivot, map_one]
  rw [size, eq]
  refine (Idele.vecHeight_smul_of_one _ _ _ pivot_eq).trans ?_
  rw [show Idele.modulus F t = Idele.modulus F (MGL.det (s.lowerProj p false)) by
    dsimp only [t]
    rw [map_mul, Idele.modulus_principal, one_mul]]
  refine mul_le_mul_of_nonneg_left ?_ (detNorm_pos (s.lowerProj p false)).le
  exact (plucker_height s _).trans (by rw [height_mul_of_mem_adelK_left _ k.prop, height_inv])

end

private lemma charge {H y w z : ℝ} {a d m : ℕ} (hH : 1 ≤ H) (hy : 0 < y)
    (hw : 1 ≤ w) (hz : (d : ℝ) ≤ z) (hm : a * z ≤ m)
    (h : H ≤ y * w ^ a) :
    y ^ (-z) ≤ (H ^ d)⁻¹ * w ^ m := by
  have H0 : 0 < H := by positivity
  have w0 : 0 < w := by positivity
  rw [Real.rpow_neg hy.le, inv_mul_eq_div, le_div_iff₀ (by positivity),
    inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ H ^ z := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hH hz
    _ ≤ (y * w ^ a) ^ z := Real.rpow_le_rpow H0.le h (le_trans (by positivity) hz)
    _ ≤ _ := by
      rw [Real.mul_rpow hy.le (by positivity), ← Real.rpow_natCast_mul w0.le,
        ← Real.rpow_natCast w m]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw hm) (by positivity)

lemma seeds {a b} (F : Type) [Field F] [NumberField F] (h : a+b=n) :
    ∀ᶠ z in atTop, ∀ {A : Family n F} {φ : Realization A}, GoodSection h z φ →
      PeriodicSeed ((Blocks.bin a b h).lower F) φ := by
  let s := Blocks.bin a b h
  obtain ⟨d,sum⟩ := Adele.exists_summable_vecHeight F (Fin (s.size false) → Fin n)
  have sf : Summable (fun q : MGL n F ⧸ s.lower F => (size s (leftOut q) ^ d)⁻¹) :=
    sum.comp_injective (flagCoords_injective s)
  filter_upwards [eventually_ge_atTop (d : ℝ)] with z hz
  obtain ⟨m,hm⟩ := exists_nat_ge (s.size false * z)
  intro A φ hφ
  refine ⟨hφ.rat, ?_, continuous_height⟩
  intro _ x v y
  obtain ⟨C,hC,bound⟩ := hφ.bound x v y
  refine ⟨m, _, fun q => ?_, sf.mul_left C, ?_⟩
  · have : 0 < size s (leftOut q) := Adele.vecHeight_pos _
    positivity
  filter_upwards [bound] with y' h
  intro g q
  obtain ⟨p,k,eq⟩ := s.iwasawa_lower_adel (rat (leftOut q) * g)
  rw [pTerm, eq, mul_assoc]
  exact (h p k k.prop).trans (mul_le_mul_of_nonneg_left
    (charge (Adele.one_le_vecHeight _) (detNorm_pos _) (one_le_height g)
      hz hm (flag_height s _ g p k eq)) hC.le)

end Eis

end OAI.NumberTheory.Langlands.RS
