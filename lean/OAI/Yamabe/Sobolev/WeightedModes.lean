module
public import OAI.Yamabe.Sobolev.ModesDefs

namespace OAI

public section
noncomputable section
namespace Yamabe.Sobolev

variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
variable [NormedAddCommGroup F]
variable {s t : ℝ}

namespace WeightedSquareSummable

variable {f g : (ι → ℤ) → E}

lemma of_le (hf : WeightedSquareSummable s f)
    {g : (ι → ℤ) → F} (C : ℝ)
    (h : ∀ n, frequencyWeight t n * ‖g n‖ ≤ C * (frequencyWeight s n * ‖f n‖)) : WeightedSquareSummable t g := by
  unfold WeightedSquareSummable at *
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (hf.mul_left (C^2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (frequencyWeight_pos _ n).le (norm_nonneg _)) (h n) _

lemma of_le_norm (hf : WeightedSquareSummable s f)
    {g : (ι → ℤ) → F} (C : ℝ) (h : ∀ n, ‖g n‖ ≤ C * ‖f n‖) : WeightedSquareSummable s g :=
  hf.of_le C fun n => by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h n) (frequencyWeight_pos _ _).le

@[simp] lemma zero : WeightedSquareSummable s (0 : (ι → ℤ) → E) := by simp [WeightedSquareSummable]

lemma mono (hf : WeightedSquareSummable s f) (h : t ≤ s) : WeightedSquareSummable t f :=
  hf.of_le 1 fun n => by rw [one_mul]; gcongr; exact frequencyWeight_mono h n

lemma neg (hf : WeightedSquareSummable s f) : WeightedSquareSummable s (-f) :=
    hf.of_le_norm 1 fun _ => by simp

lemma add (hf : WeightedSquareSummable s f) (hg : WeightedSquareSummable s g) :
    WeightedSquareSummable s (f + g) := by
  unfold WeightedSquareSummable at *
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    ((hf.add hg).mul_left 2)
  have h := frequencyWeight_pos s n
  have h' := mul_le_mul_of_nonneg_left (norm_add_le (f n) (g n)) h.le
  refine (pow_le_pow_left₀ (by positivity) h' 2).trans ?_
  rw [mul_add]
  exact add_sq_le

lemma sub (hf : WeightedSquareSummable s f) (hg : WeightedSquareSummable s g) :
    WeightedSquareSummable s (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma smul [NormedSpace ℝ E] (hf : WeightedSquareSummable s f) (c : ℝ) :
    WeightedSquareSummable s (c • f) :=
  hf.of_le_norm ‖c‖ fun _ => by simp [norm_smul]

lemma nsmul (hf : WeightedSquareSummable s f) (c : ℕ) : WeightedSquareSummable s (c • f) :=
  hf.of_le_norm c fun _ => norm_nsmul_le

lemma zsmul (hf : WeightedSquareSummable s f) (c : ℤ) : WeightedSquareSummable s (c • f) :=
  hf.of_le_norm |(c : ℝ)| fun _ => norm_zsmul_le _ _

lemma map [NormedSpace ℝ E] [NormedSpace ℝ F] (hf : WeightedSquareSummable s f)
    (L : E →L[ℝ] F) : WeightedSquareSummable s (fun n => L (f n)) :=
  hf.of_le_norm ‖L‖ fun _ => L.le_opNorm _

end WeightedSquareSummable

namespace Modes

lemma coef_injective : Function.Injective (coef (ι:=ι) (E:=E) (s:=s)) :=
  fun _ _ h => Modes.ext h

instance : Zero (Modes ι E s) := ⟨⟨0, WeightedSquareSummable.zero⟩⟩
instance : Neg (Modes ι E s) := ⟨fun x => ⟨-x.coef, x.mem.neg⟩⟩
instance : Add (Modes ι E s) := ⟨fun x y => ⟨x.coef + y.coef, x.mem.add y.mem⟩⟩
instance : Sub (Modes ι E s) := ⟨fun x y => ⟨x.coef - y.coef, x.mem.sub y.mem⟩⟩
instance : SMul ℕ (Modes ι E s) := ⟨fun c x => ⟨c • x.coef, x.mem.nsmul c⟩⟩
instance : SMul ℤ (Modes ι E s) := ⟨fun c x => ⟨c • x.coef, x.mem.zsmul c⟩⟩
instance [NormedSpace ℝ E] : SMul ℝ (Modes ι E s) :=
  ⟨fun c x => ⟨c • x.coef, x.mem.smul c⟩⟩

instance : AddCommGroup (Modes ι E s) :=
  coef_injective.addCommGroup coef rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma coef_zero : (0 : Modes ι E s).coef = 0 := rfl
@[simp] lemma coef_neg (a : Modes ι E s) : (-a).coef = -a.coef := rfl
@[simp] lemma coef_add (a b : Modes ι E s) : (a + b).coef = a.coef + b.coef := rfl
@[simp] lemma coef_sub (a b : Modes ι E s) : (a - b).coef = a.coef - b.coef := rfl
@[simp] lemma coef_nsmul (c : ℕ) (a : Modes ι E s) : (c • a).coef = c • a.coef := rfl
@[simp] lemma coef_zsmul (c : ℤ) (a : Modes ι E s) : (c • a).coef = c • a.coef := rfl

@[simp] lemma coef_sum {κ : Type*} (u : Finset κ) (f : κ → Modes ι E s) :
    (∑ i ∈ u, f i).coef = ∑ i ∈ u, (f i).coef :=
  map_sum (⟨⟨coef, rfl⟩, fun _ _ => rfl⟩ : _ →+ _) f u

section Scalar
variable [NormedSpace ℝ E]

instance : Module ℝ (Modes ι E s) :=
  Function.Injective.module ℝ ⟨⟨coef, rfl⟩, fun _ _ => rfl⟩ coef_injective
    (fun _ _ => rfl)

@[simp] lemma coef_smul (c : ℝ) (a : Modes ι E s) : (c • a).coef = c • a.coef := rfl

lemma weighted_mem (f : (ι → ℤ) → E) :
    Memℓp (fun n => frequencyWeight s n • f n) 2 ↔ WeightedSquareSummable s f := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (frequencyWeight_pos _ _), ENNReal.toReal_ofNat,
    Real.rpow_ofNat, WeightedSquareSummable]

def weightedLinear : Modes ι E s ≃ₗ[ℝ] lp (fun _n : ι → ℤ => E) 2 where
  toFun a := ⟨fun n => frequencyWeight s n • a.coef n, (weighted_mem _).mpr a.mem⟩
  map_add' a b := by ext n; exact smul_add _ _ _
  map_smul' c a := by ext; simp [smul_comm c]
  invFun v := ⟨fun n => (frequencyWeight s n)⁻¹ • v n, by
    rw [← weighted_mem]
    simp only [smul_inv_smul₀ (frequencyWeight_pos _ _).ne']
    exact lp.memℓp v⟩
  left_inv a := by ext; exact inv_smul_smul₀ (frequencyWeight_pos _ _).ne' _
  right_inv v := by ext; exact smul_inv_smul₀ (frequencyWeight_pos _ _).ne' _

instance : NormedAddCommGroup (Modes ι E s) :=
  NormedAddCommGroup.induced _ _ weightedLinear weightedLinear.injective

instance : NormedSpace ℝ (Modes ι E s) :=
  NormedSpace.induced ℝ _ _ weightedLinear

def weighted : Modes ι E s ≃ₗᵢ[ℝ] lp (fun _n : ι → ℤ => E) 2 where
  toLinearEquiv := weightedLinear
  norm_map' _ := rfl

lemma weighted_apply (a : Modes ι E s) (n : ι → ℤ) :
    weighted a n = frequencyWeight s n • a.coef n := by rfl

lemma norm_sq (a : Modes ι E s) : ‖a‖^2 = ∑' n, (frequencyWeight s n * ‖a.coef n‖)^2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num) (weighted a)
  simpa [weighted_apply, norm_smul, abs_of_pos (frequencyWeight_pos _ _)] using h

lemma weighted_coef_le (a : Modes ι E s) (n : ι → ℤ) : frequencyWeight s n * ‖a.coef n‖ ≤ ‖a‖ := by
  simpa [weighted_apply, norm_smul, abs_of_pos (frequencyWeight_pos _ _)] using
    lp.norm_apply_le_norm (by norm_num) (weighted a) n

lemma coef_le (a : Modes ι E s) (n : ι → ℤ) : ‖a.coef n‖ ≤ (frequencyWeight s n)⁻¹ * ‖a‖ :=
  (le_inv_mul_iff₀ (frequencyWeight_pos s n)).mpr (weighted_coef_le _ _)

def coefL (n : ι → ℤ) : Modes ι E s →L[ℝ] E :=
  LinearMap.mkContinuous ⟨⟨fun a => a.coef n, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (frequencyWeight s n)⁻¹ (fun a => a.coef_le n)

@[simp] lemma coefL_apply (n : ι → ℤ) (a : Modes ι E s) : coefL n a = a.coef n := by rfl

instance [CompleteSpace E] : CompleteSpace (Modes ι E s) :=
  (weighted.toIsometryEquiv.completeSpace_iff).mpr inferInstance

end Scalar

instance [InnerProductSpace ℝ E] : InnerProductSpace ℝ (Modes ι E s) :=
  InnerProductSpace.induced weightedLinear

end Modes

end Yamabe.Sobolev

end

end

end OAI
