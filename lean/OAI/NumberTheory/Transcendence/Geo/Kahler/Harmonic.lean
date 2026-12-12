module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalHodge
public import OAI.NumberTheory.Transcendence.Geo.Kahler.CupOp
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Hodge–Riemann on harmonics

Identify the Weyl star on harmonic cohomology with the restriction
of Weyl on all forms; conclude positivity of the Lefschetz form against
Weil. This uses an algebraic trace normalization even in the disconnected
case: the positive density class divided by the Kähler volume, acting by
multiplication on degree-zero harmonic forms, has positive trace. Indeed
it is a nonzero positive operator.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler.KForm

open Form Module
open scoped ComplexOrder

-- Throughout assume compact Hausdorff.


variable {X : Type*} [TopologicalSpace X] [Plots X] [CManifold X]
  [CompactSpace X] [T2Space X] (τ : KForm X) {i j k : ℤ}

@[expose] def harm (i : ℤ) : Submodule ℂ (Form X) :=
  Form.piece i ⊓ τ.harmonic

omit [T2Space X] in
lemma mem_harm {α : Form X} : α ∈ τ.harm i ↔ α.HasDeg i ∧ α ∈ τ.harmonic := Iff.rfl

omit [T2Space X] in
lemma harm_deg (x : τ.harm i) : (x : Form X).HasDeg i := (τ.mem_harm.mp x.property).1

omit [T2Space X] in
lemma harm_mem (x : τ.harm i) : x.val ∈ τ.harmonic := (τ.mem_harm.mp x.property).2

lemma harm_closed (x : τ.harm i) : d x.val = 0 := τ.d_harmonic (τ.harm_mem x)

instance : FiniteDimensional ℂ (τ.harm i) :=
  Submodule.finiteDimensional_of_le (S₂ := τ.harmonic) inf_le_right

omit [T2Space X] in
lemma negative (i) (hi : i < 0) : Subsingleton (τ.harm i) :=
  (subsingleton_iff_forall_eq (0 : τ.harm i)).mpr fun x =>
    Subtype.ext ((τ.harm_deg x).eq_zero_of_neg hi)

@[expose] def unit : τ.harm 0 :=
  ⟨1, τ.mem_harm.mpr ⟨hasDeg_one, τ.harmonic_one⟩⟩

@[expose] def ω : τ.harm 2 :=
  ⟨τ.form, τ.mem_harm.mpr ⟨τ.deg, τ.harmonic_form⟩⟩

@[expose] def realH (x : τ.harm i) : τ.harm i :=
  ⟨bar x.val, τ.mem_harm.mpr ⟨(τ.harm_deg x).bar, τ.harmonic_bar (τ.harm_mem x)⟩⟩

def weilH : End ℂ (τ.harm i) :=
  weilForm.toLinearMap.restrict fun α h => τ.mem_harm.mpr
    ⟨by rw [LinearEquiv.coe_coe, weilForm_eq]; exact (τ.mem_harm.mp h).1.twist ..,
     τ.harmonic_weil (τ.mem_harm.mp h).2⟩

omit [T2Space X] in
lemma weilH_val (x : τ.harm i) : (τ.weilH x).val = weilForm x.val := by rfl

def cup : CupOp ℂ (fun i => τ.harm i) where
  cup h := LinearMap.mk₂ ℂ (fun x y => ⟨τ.P (x.val * y.val),
      τ.mem_harm.mpr ⟨τ.P_deg (h ▸ (τ.harm_deg x).mul (τ.harm_deg y)), τ.P_mem _⟩⟩)
    (by intros; apply Subtype.ext; simp [add_mul])
    (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp [mul_add])
    (by intros; apply Subtype.ext; simp)

lemma cup_val (h : i+j=k) (x : τ.harm i) (y : τ.harm j) :
    (τ.cup.cup h x y).val = τ.P (x.val * y.val) := by rfl

lemma cup_ω (h : 2+i=k) (x : τ.harm i) :
    (τ.cup.cup h τ.ω x).val = τ.L x.val := by
  rw [τ.cup_val, show τ.ω.val = τ.form by rfl, ← τ.L_apply]
  exact τ.P_self (τ.harmonic_L (τ.harm_mem x))

lemma powMul_ω (n : ℕ) (h : n*2+i=k) (x : τ.harm i) :
    (τ.cup.powMul τ.ω n h x).val = (τ.L ^ n) x.val := by
  induction n generalizing k with
  | zero =>
    obtain rfl : i=k := by omega
    simp
  | succ n ih =>
    rw [τ.cup.powMul_succ _ _ _ rfl, τ.cup_ω, ih, pow_succ', End.mul_apply]

section

variable {s : ℕ} (hd : PureDim X s)
include hd

def weylH (he : 2*(s:ℤ)-i=j) : τ.harm i →ₗ[ℂ] τ.harm j :=
  τ.triple.weyl.toLinearMap.restrict fun _ h => τ.mem_harm.mpr
    ⟨he ▸ τ.w_deg hd (τ.mem_harm.mp h).1, τ.harmonic_w hd (τ.mem_harm.mp h).2⟩

omit [T2Space X] in
lemma weylH_val (he : 2*(s:ℤ)-i=j) (x : τ.harm i) :
    (τ.weylH hd he x).val = τ.triple.weyl x.val := by rfl

lemma finrank_le (he : 2*(s:ℤ)-i=j) :
    finrank ℂ (τ.harm i) ≤ finrank ℂ (τ.harm j) := by
  apply LinearMap.finrank_le_finrank_of_injective (f := τ.weylH hd he)
  intro x y h
  exact Subtype.ext (τ.triple.weyl.injective (congrArg Subtype.val h))

omit [T2Space X] in
lemma weight_harm {n : ℕ} (x : τ.harm ((s:ℤ)-n)) : τ.triple.h x.val = (-(n:ℂ)) • x.val := by
  change τ.H _ = _
  simpa using (τ.H_eq hd).mpr (τ.harm_deg x)

lemma hardLefschetz : τ.cup.HardLefschetz s τ.ω := by
  intro n
  have he : finrank ℂ (τ.harm ((s:ℤ)-n)) = finrank ℂ (τ.harm ((s:ℤ)+n)) :=
    le_antisymm (τ.finrank_le hd (by omega)) (τ.finrank_le hd (by omega))
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank he,
    and_self, injective_iff_map_eq_zero]
  intro x hx
  have hz := congrArg Subtype.val hx
  rw [τ.powMul_ω] at hz
  exact Subtype.ext (τ.triple.eq_zero_of_primitive (τ.weight_harm hd x) hz)

lemma weyl : τ.cup.Weyl s τ.ω i (τ.weylH hd rfl) := by
  intro n r hr h x hx
  apply Subtype.ext
  rw [τ.weylH_val, τ.powMul_ω, Submodule.coe_smul_of_tower, τ.powMul_ω]
  have hk := congrArg Subtype.val (hx.powMul rfl)
  rw [τ.powMul_ω] at hk
  exact τ.triple.weyl_string (τ.weight_harm hd x) hk hr

end

/-! ### Degree zero -/

omit [T2Space X] in
lemma S_mul_deg_zero {g : Form X} (hg : g.HasDeg 0) (α : Form X) :
    τ.S (g * α) = g * τ.S α := by
  refine form_ext fun e _ hy => ?_
  rw [τ.eval_S e hy, eval_mul, eval_mul, τ.eval_S e hy,
    hg.eval_deg_zero (e.symm.smoothAt hy), ← Algebra.smul_def,
    ← Algebra.smul_def, map_smul]

omit [T2Space X] in
lemma S_one {s : ℕ} (hd : PureDim X s) :
    τ.S 1 = (s.factorial:ℂ)⁻¹ • τ.form ^ s := by
  refine form_ext fun e _ hy => ?_
  rw [τ.eval_S e hy, eval_one (tests_chart e hy), eval_smul,
    eval_pow _ _ (tests_chart e hy), (τ.positive e hy).hstar_one,
    cn_dim, pure_n hd e hy]

/-- Multiplication in degree zero is ordinary multiplication. -/
lemma cup_zero (g z : τ.harm 0) :
    (τ.cup.cup (zero_add _) g z).val = g.val * z.val := by
  rw [τ.cup_val]
  apply τ.P_self
  exact τ.harmonic_of_deg_zero ((τ.harm_deg g).mul (τ.harm_deg z))
    (by rw [d_mul, τ.harm_closed g, τ.harm_closed z, zero_mul, mul_zero, add_zero])

/-! ### Density as product with Weyl -/

omit [T2Space X] in
lemma product_weyl {α : Form X} (ha : α.HasDeg i) :
    CupOp.sign i • (bar α * τ.triple.weyl (weilForm α)) =
      reverseForm (bar α) * τ.S α := by
  have sg : (CupOp.sign i : ℂ) = revCoeff (i+1) := by
    unfold CupOp.sign Cx.sign revCoeff
    rw [Int.cast_negOnePow, add_sub_cancel_right, mul_comm i]
  have h : τ.S α = τ.triple.weyl (weilForm (sign α)) := by
    rw [τ.S_eq]
    congr 1
    apply weilForm.injective
    rw [LinearEquiv.apply_symm_apply, weilForm_sq, sign_sign]
  rw [← Int.cast_smul_eq_zsmul ℂ, sg, h, reverseForm_eq ha.bar, ha.sign_eq,
    map_smul, map_smul, smul_mul_smul_comm, revCoeff_step]

lemma closed_product {s : ℕ} (hd : PureDim X s) (x : τ.harm i) :
    d (reverseForm (bar x.val) * τ.S x.val) = 0 := by
  rw [← τ.product_weyl (τ.harm_deg x), map_zsmul, d_mul, d_bar, τ.harm_closed,
    τ.d_harmonic (τ.harmonic_w hd (τ.harmonic_weil (τ.harm_mem x))),
    map_zero, zero_mul, mul_zero, add_zero, smul_zero]

omit [T2Space X] in
private lemma product_mul (x : τ.harm i) (z : τ.harm 0) :
    reverseForm (bar (z.val * x.val)) * τ.S (z.val * x.val) =
      (bar z.val * z.val) * (reverseForm (bar x.val) * τ.S x.val) := by
  have deg : (bar (z.val * x.val)).HasDeg i := by
    simpa only [zero_add] using ((τ.harm_deg z).mul (τ.harm_deg x)).bar
  rw [reverseForm_eq deg, reverseForm_eq (τ.harm_deg x).bar,
    τ.S_mul_deg_zero (τ.harm_deg z), map_mul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [← mul_assoc (bar x.val), ← (τ.harm_deg z).comm_zero, mul_assoc]

lemma integral_mul_P {f : Form X} (hf : f.HasDeg 0) (hc : d f = 0)
    {α : Form X} (ha : d α = 0) :
    manifoldIntegral (f * τ.P α) = manifoldIntegral (f * α) := by
  have h := manifoldIntegral_stokes (f * τ.K α)
  rw [d_mul, hc, zero_mul, zero_add, hf.sign_eq, zpow_zero, one_smul, τ.d_K_closed ha,
    mul_sub, map_sub, sub_eq_zero] at h
  exact h.symm

variable {s : ℕ} (hd : PureDim X s)
include hd

private lemma metric_diag (x : τ.harm i) (g : τ.harm 0)
    (he : τ.form ^ s * g.val = τ.P (reverseForm (bar x.val) * τ.S x.val))
    (z : τ.harm 0) :
    τ.metric z.val (τ.cup.cup (zero_add _) g z).val =
      (s.factorial:ℂ)⁻¹ * τ.metric (z.val * x.val) (z.val * x.val) := by
  rw [τ.metric_apply, τ.metric_apply, τ.product_mul,
    ← τ.integral_mul_P ((τ.harm_deg z).bar.mul (τ.harm_deg z))
      (by rw [d_mul, d_bar, τ.harm_closed, map_zero, zero_mul, mul_zero, zero_add])
      (τ.closed_product hd x), ← he, ← smul_eq_mul (s.factorial:ℂ)⁻¹, ← map_smul]
  rw [reverseForm_eq (τ.harm_deg z).bar, show revCoeff 0 = 1 by simp [revCoeff], one_smul]
  have gz := τ.cup_zero g z
  rw [(τ.harm_deg g).comm_zero] at gz
  have aux : τ.S (τ.cup.cup (zero_add _) g z).val =
      (z.val * g.val) * ((s.factorial:ℂ)⁻¹ • τ.form ^ s) := by
    rw [← τ.S_one hd, ← gz, ← τ.S_mul_deg_zero (τ.harm_deg _), mul_one]
  rw [aux, ← (τ.harm_deg g).comm_zero (τ.form ^ s)]
  simp only [mul_smul_comm, mul_assoc]

omit hd in
private lemma trace_aux {V E : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : End ℂ V) {c : ℂ} (hc : 0 < c) {f : V →ₗ[ℂ] E} (hn : f ≠ 0)
    (he : ∀ v, inner ℂ v (A v) = c * inner ℂ (f v) (f v)) :
    0 < LinearMap.trace ℂ V A := by
  let b := stdOrthonormalBasis ℂ V
  obtain ⟨j,hj⟩ : ∃ j, f (b j) ≠ 0 := by
    by_contra! h
    exact hn (b.toBasis.ext fun j => h j)
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [he]
  exact Finset.sum_pos' (fun _ _ => mul_nonneg hc.le
      ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) _).symm⟩)
    ⟨j, Finset.mem_univ _, mul_pos hc ⟨(re_inner_self_pos (𝕜 := ℂ)).mpr hj,
      (inner_self_im (𝕜 := ℂ) _).symm⟩⟩

private lemma trace_pos {x : τ.harm i} (hx : x ≠ 0) (g : τ.harm 0)
    (he : τ.form ^ s * g.val = τ.P (reverseForm (bar x.val) * τ.S x.val)) :
    0 < LinearMap.trace ℂ (τ.harm 0) (τ.cup.cup (zero_add (0:ℤ)) g) := by
  have pos : 0 < (s.factorial:ℂ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos s))
  let f := LinearMap.mulRight ℂ x.val ∘ₗ (τ.harm 0).subtype
  have ne : f ≠ 0 := fun eq => by
    have eq1 : 1 * x.val = 0 := LinearMap.congr_fun eq τ.unit
    exact hx (Subtype.ext (by simpa using eq1))
  let := τ.normed
  let := τ.ips
  exact trace_aux _ pos ne (τ.metric_diag hd x g he)

/-- **Hodge–Riemann** on harmonic forms, with the algebraic trace normalization. -/
theorem positive_lefForm (i : ℤ) :
    ∃ B, τ.cup.LefForm s τ.ω i B ∧
      ∀ x : τ.harm i, x ≠ 0 → 0 < B (τ.realH x) (τ.weilH x) := by
  let L := τ.hardLefschetz hd
  refine ⟨_, ⟨L, _, τ.weyl hd, rfl⟩, ?_⟩
  intro x hx
  rw [L.form_apply, ← map_zsmul]
  generalize hv : CupOp.sign i • (_ : τ.harm (2*(s:ℤ))) = v
  obtain ⟨g,rfl⟩ := (L.bijective s (j := 0) (by omega) (by omega)).2 v
  rw [L.volTrace_powMul]
  refine τ.trace_pos hd hx g ?_
  have h := congrArg Subtype.val hv.symm
  rw [τ.powMul_ω, τ.L_pow, Submodule.coe_smul_of_tower,
    τ.cup_val, τ.weylH_val, τ.weilH_val, ← map_zsmul] at h
  rw [h, ← τ.product_weyl (τ.harm_deg x)]
  rfl

end OAI.NumberTheory.Transcendence.Analytic.Kahler.KForm
