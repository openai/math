module

public import OAI.NumberTheory.Langlands.MGL.TW.LocalWeights
public import OAI.NumberTheory.Langlands.MGL.Decay
public import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.MGL.BasicMap

/-!
# Global diagonal inequalities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL.TW
open Filter

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem product_finite {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {ι : Type*} {f : ι → M} (hf : ∀ᶠ i in cofinite, f i = 1) :
    HasProd f (∏ᶠ i, f i) := by
  rw [← tprod_eq_finprod (L := .unconditional ι) hf]
  exact (multipliable_of_hasFiniteMulSupport hf).hasProd

theorem product_mono {ι : Type*} {f g : ι → ℝ} {x y : ℝ}
    (hf : HasProd f x) (hg : HasProd g y) (h : ∀ i, 0 ≤ f i ∧ f i ≤ g i) : x ≤ y :=
  le_of_tendsto_of_tendsto' hf hg (fun _ =>
    Finset.prod_le_prod₀ (fun i _ => (h i).1) (fun i _ => (h i).2))

section
variable (a : Fin n → Idele F)

theorem one_le_D : 1 ≤ diagWeightGlobal a :=
  one_le_finprod (fun _ => one_le_diagWeight _)
theorem one_le_R : 1 ≤ ratiosGlobal a :=
  one_le_finprod (fun _ => one_le_ratios _)
theorem D_pos : 0 < diagWeightGlobal a := zero_lt_one.trans_le (one_le_D _)
theorem R_pos : 0 < ratiosGlobal a := zero_lt_one.trans_le (one_le_R _)

theorem eventually_uvol :
    ∀ᶠ v : Place F in cofinite, ∀ i, uvol (a i v) = 1 := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [(a i).eventually_modulusUnits] with v hv
  exact congrArg (fun x : NNRealˣ => (x.val : ℝ)) hv

theorem product_D : HasProd (fun v : Place F => diagWeight (fun i => a i v))
    (diagWeightGlobal a) := by
  apply product_finite
  filter_upwards [eventually_uvol a] with v hv
  simp [diagWeight,hv]

theorem eventually_R : ∀ᶠ v : Place F in cofinite, ratios (fun i => a i v) = 1 := by
  filter_upwards [eventually_uvol a] with v hv
  refine le_antisymm ((ratios_le_iff ..).mpr ⟨le_rfl,fun i j _ => ?_⟩)
    (one_le_ratios _)
  simp [hv]

theorem product_R : HasProd (fun v : Place F => ratios (fun i => a i v))
    (ratiosGlobal a) := product_finite (eventually_R _)

theorem height_le : height (diag a) ≤ diagWeightGlobal a := by
  refine product_mono (product_finite ?_) (product_D a) (fun v => ?_)
  · filter_upwards [eventually_maxK (diag a)] with v hv
    rw [groupSize_of_mem_maxK hv, one_pow]
  · rw [eval_diag]
    exact ⟨pow_nonneg (zero_le_one.trans (one_le_groupSize _)) _, size_diag _⟩

end

theorem one_le_V (x : Fin n → Adele F) : 1 ≤ Adele.vecHeight x :=
  one_le_finprod (fun _ => one_le_pow₀ (le_max_left ..))
theorem V_pos (x : Fin n → Adele F) : 0 < Adele.vecHeight x :=
  zero_lt_one.trans_le (one_le_V x)

theorem product_V (x : Fin n → Adele F) : HasProd
    (fun v : Place F => vecSize (fun i => x i v) ^ absDegree v.Comp) (Adele.vecHeight x) := by
  apply product_finite
  have h : ∀ᶠ v : Place F in cofinite, ∀ i, ‖x i v‖ ≤ 1 := by
    refine eventually_all.mpr (fun i => Place.eventually_iff_finite.mpr ?_)
    exact Place.eventually_iff_finite.mp (x i).eventually
  filter_upwards [h] with v hv
  have hle : (⨆ i, ‖x i v‖) ≤ 1 := by
    cases isEmpty_or_nonempty (Fin n)
    · simp
    · exact ciSup_le hv
  rw [vecSize,max_eq_left hle, one_pow]

def cost (F : Type) [Field F] [NumberField F] (n : ℕ) : ℝ :=
  ∏ᶠ v : Place F, penalty n v.Comp ^ absDegree v.Comp

theorem one_le_cost : 1 ≤ cost F n :=
  one_le_finprod (fun _ => one_le_pow₀ one_le_penalty)

theorem cost_pos : 0 < cost F n := zero_lt_one.trans_le one_le_cost

theorem product_cost : HasProd
    (fun v : Place F => penalty n v.Comp ^ absDegree v.Comp) (cost F n) := by
  apply product_finite
  refine Place.eventually_iff_finite.mpr (.of_forall fun v => ?_)
  rw [penalty,ite_eq_right (not_isArch _),one_pow]

/-- The main weight inequality. -/
theorem bound (a : Fin n → Idele F) (k : adelK n F) :
    diagWeightGlobal a * detNorm (diag a) ≤
      (ratiosGlobal a ^ n *
        (cost F n * Adele.vecHeight (lastRow (diag a * k.val)))) ^ (2*n) := by
  refine product_mono ((product_D a).mul (hasProd_detNorm _))
    ((((product_R a).pow n).mul (product_cost.mul (product_V _))).pow (2*n))
    (fun v => ⟨mul_nonneg (diagWeight_pos _).le (detNorm_pos _).le, ?_⟩)
  have he : (fun i => lastRow (diag a * k.val) i v) = lastRow (eval v (diag a * k.val)) :=
    (lastRow_map (Adele.eval v).toRingHom _).symm
  rw [he,map_mul,eval_diag, ← mul_pow]
  exact product_le _ _ (mem_adelK.mp k.2 v)

def order (n : ℕ) (s : ℝ) : ℕ := 2*n * ⌈s⌉₊

theorem bound_pow (a : Fin n → Idele F) (k : adelK n F) (d : ℕ) (s : ℝ) (hs : d ≤ s) :
    diagWeightGlobal a ^ d * detNorm (diag a) ^ s ≤
      ratiosGlobal a ^ (n * order n s) *
        Adele.vecHeight (lastRow (diag a * k.val)) ^ order n s *
          cost F n ^ order n s := by
  let R := ratiosGlobal a
  let V := Adele.vecHeight (lastRow (diag a * k.val))
  let C := cost F n
  let b := (R ^ n * (C * V)) ^ (2*n)
  have hb : 1 ≤ b := one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_R _)) (one_le_mul_of_one_le_of_one_le one_le_cost (one_le_V _)))
  have hd : diagWeightGlobal a ^ d ≤ diagWeightGlobal a ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_D _) hs
  have hδ := detNorm_pos (diag a)
  calc
    _ ≤ (diagWeightGlobal a * detNorm (diag a)) ^ s := by
      rw [Real.mul_rpow (D_pos _).le hδ.le]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ b ^ s := Real.rpow_le_rpow (mul_nonneg (D_pos _).le hδ.le)
      (bound a k) ((Nat.cast_nonneg d).trans hs)
    _ ≤ b ^ ⌈s⌉₊ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hb (Nat.le_ceil s)
    _ = R ^ (n * order n s) * V ^ order n s * C ^ order n s := by
      unfold b order
      rw [← pow_mul,mul_pow,mul_pow, ← pow_mul]
      ring
    _ = _ := rfl

end OAI.NumberTheory.Langlands.MGL.TW
