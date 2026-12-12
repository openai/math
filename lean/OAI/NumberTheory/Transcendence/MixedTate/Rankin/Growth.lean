module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Eis
public import Mathlib.NumberTheory.ModularForms.Bounds

/-! # Growth

Elementary polynomial growth estimates and interaction with cusp decay.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

namespace PolyBound

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f g : ℂ → E} {u : ℂ → F}

lemma bound (hf : PolyBound f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ z : ℂ, 0 < z.im → ‖f z‖ ≤ C * size z ^ d := by
  obtain ⟨C,d,h⟩ := hf
  refine ⟨|C|,abs_nonneg _,d, fun z hz => (h z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

lemma const (c : E) : PolyBound (fun _ => c) :=
  ⟨‖c‖,0,by simp⟩

lemma of_le (hf : PolyBound f) (h : ∀ z : ℂ, 0 < z.im → ‖u z‖ ≤ ‖f z‖) : PolyBound u := by
  obtain ⟨C,d,hf⟩ := hf
  exact ⟨C,d,fun _ hz => (h _ hz).trans (hf _ hz)⟩

lemma congr (hf : PolyBound f) (h : ∀ z : ℂ, 0 < z.im → f z = g z) : PolyBound g :=
  hf.of_le fun z hz => (congrArg _ (h z hz)).ge

lemma norm (hf : PolyBound f) : PolyBound (fun z => ‖f z‖) :=
  hf.of_le fun _ _ => (norm_norm _).le

lemma add (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun z => f z + g z) := by
  obtain ⟨C,hC,d,hd⟩ := hf.bound
  obtain ⟨B,hB,e,he⟩ := hg.bound
  refine ⟨C+B,max d e,fun z hz => (norm_add_le ..).trans
    ((add_le_add (hd z hz) (he z hz)).trans ?_)⟩
  change _ ≤ (C+B) * size z ^ _
  have h := (size_ge hz).1
  rw [add_mul]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

lemma neg (hf : PolyBound f) : PolyBound (fun z => -f z) :=
  hf.of_le fun _ _ => (norm_neg _).le

lemma sub (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E}
    (h : ∀ i ∈ s, PolyBound (f i)) : PolyBound (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (0 : E)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma apply {ι : Type*} [Fintype ι] {v : ℂ → ι → E} (hv : PolyBound v) (i : ι) :
    PolyBound (fun z => v z i) :=
  hv.of_le fun _ _ => norm_le_pi_norm _ _

lemma smul [SMulZeroClass E F] [IsBoundedSMul E F] (hf : PolyBound f) (hu : PolyBound u) :
    PolyBound (fun z => f z • u z) := by
  obtain ⟨C,hC,d,hd⟩ := hf.bound
  obtain ⟨B,_,e,he⟩ := hu.bound
  refine ⟨C*B,d+e,fun z hz => ?_⟩
  have := zero_le_one.trans (size_ge hz).1
  apply ((norm_smul_le ..).trans
    (mul_le_mul (hd z hz) (he z hz) (norm_nonneg _) (by positivity))).trans
  rw [pow_add]
  exact (mul_mul_mul_comm ..).le

end

section

variable {R : Type*} [NormedCommRing R] {f g : ℂ → R}

lemma mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun z => f z * g z) :=
  hf.smul hg

lemma pow (hf : PolyBound f) (n : ℕ) : PolyBound (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using const (1:R)
  | succ n ih => simp_rw [pow_succ]; exact ih.mul hf

lemma prod {ι : Type*} {s : Finset ι} {f : ι → ℂ → R}
    (h : ∀ i ∈ s, PolyBound (f i)) : PolyBound (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (1 : R)
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end

lemma poly_size : PolyBound size :=
  ⟨1,1,fun z hz => by
    rw [one_mul,pow_one, Real.norm_of_nonneg (zero_le_one.trans (size_ge hz).1)]
    exact le_rfl⟩

lemma self : PolyBound (fun z : ℂ => z) :=
  poly_size.of_le fun _ hz => (size_ge hz).2.1.trans (le_abs_self _)

lemma im : PolyBound (fun z : ℂ => z.im) :=
  self.of_le fun _ _ => Complex.abs_im_le_norm _

lemma inv_im : PolyBound (fun z : ℂ => z.im⁻¹) :=
  poly_size.of_le fun _ hz => (Real.norm_of_nonneg (by positivity)).trans_le
    ((size_ge hz).2.2.trans (le_abs_self _))

lemma ofReal {f : ℂ → ℝ} (hf : PolyBound f) : PolyBound (fun z => (f z : ℂ)) :=
  hf.of_le fun _ _ => (Complex.norm_real _).le

lemma «conj» {f : ℂ → ℂ} (hf : PolyBound f) : PolyBound (fun z => conj (f z)) :=
  hf.of_le fun _ _ => (RCLike.norm_conj _).le

lemma poly_v (k : Fin 2) : PolyBound (fun z => v z k) := by
  fin_cases k
  · exact self
  · exact const _

lemma poly_pairing (k : Fin 2) : PolyBound (fun z => pairing z k) := by
  fin_cases k
  · exact const _
  · exact self.conj.neg

lemma poly_env (M : ℕ) : PolyBound (env M) :=
  (const _).mul (poly_size.pow 2)

variable {M : ℕ} [NeZero M] {r s : ZMod M}

lemma poly_eis (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) : PolyBound (eis m r s) :=
  (properties m hr hs).polyBound

lemma poly_P (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) : PolyBound (P m r s) :=
  (properties m hr hs).polyBoundP

lemma poly_contracted (m : ℕ) (hr : r ≠ 0) (hs : s ≠ 0) :
    PolyBound (contracted m r s) :=
  sum fun b _ => ((poly_P m hr hs).apply b).mul (prod fun _ _ => poly_pairing _)

/-- Pull back a function on the upper half plane. -/
def up {E : Type*} (f : ℍ → E) (z : ℂ) := f (ofComplex z)

lemma up_coe {E : Type*} (f : ℍ → E) (z : ℍ) : up f ↑z = f z := by simp [up]

lemma of_up_eq {E : Type*} [NormedAddCommGroup E] {f g : ℂ → E} (hf : PolyBound f)
    (eq : ∀ z : ℍ, f z = g z) : PolyBound g :=
  hf.congr fun z hz => eq ⟨z,hz⟩

lemma denom_sl (g : SL(2, ℤ)) : PolyBound (fun z : ℂ => denom g z) :=
  (((const (g 1 0 : ℂ)).mul self).add (const (g 1 1 : ℂ))).of_up_eq
    fun z => (ModularGroup.denom_apply g z).symm

lemma inv_denom_sl (g : SL(2, ℤ)) : PolyBound (fun z : ℂ => (denom g z)⁻¹) := by
  by_cases h : g 1 0 = 0
  · exact (const (g 1 1 : ℂ)⁻¹).of_up_eq (by simp [ModularGroup.denom_apply,h])
  refine inv_im.of_le (fun z hz => ?_)
  dsimp
  have hD : z.im ≤ ‖denom g z‖ := by
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [show denom g z = g 1 0 * z + g 1 1 from ModularGroup.denom_apply g ⟨z,hz⟩]
    have h1 : (1:ℝ) ≤ |(g 1 0 : ℝ)| := by
      exact_mod_cast Int.one_le_abs h
    simpa [abs_mul,abs_of_pos hz] using le_mul_of_one_le_left hz.le h1
  rw [norm_inv,abs_of_nonneg (by positivity)]
  exact inv_anti₀ hz hD

lemma smul_sl (g : SL(2, ℤ)) :
    PolyBound (up (fun z => ((g • z : ℍ) : ℂ))) := by
  refine ((((const (g 0 0 : ℂ)).mul self).add (const (g 0 1 : ℂ))).mul (inv_denom_sl g)).of_up_eq ?_
  intro z
  rw [up_coe, ← sl_mul_denom, mul_inv_cancel_right₀ (denom_ne_zero _ _)]

lemma size_smul_sl (g : SL(2, ℤ)) :
    PolyBound (up (fun z => size ↑(g • z))) := by
  refine (((const 1).add (smul_sl g).norm).add
    (((denom_sl g).norm.pow 2).mul inv_im)).of_up_eq ?_
  intro z
  simp only [up_coe,size,coe_im, ModularGroup.im_smul_eq_div_normSq, inv_div,
    Complex.normSq_eq_norm_sq, ← div_eq_mul_inv]

lemma comp_smul {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} (hf : PolyBound f)
    (g : SL(2, ℤ)) : PolyBound (up (fun z => f ↑(g • z))) := by
  obtain ⟨C,d,h⟩ := hf
  exact ((const C).mul ((size_smul_sl g).pow d)).of_le fun z _ =>
    (h _ (g • ofComplex z).2).trans (le_abs_self _)

lemma denom_zpow (g : SL(2, ℤ)) (k : ℤ) :
    PolyBound (fun z => denom g z ^ k) := by
  cases k with
  | ofNat n => exact (denom_sl g).pow n
  | negSucc n => simpa [inv_pow] using (inv_denom_sl g).pow (n+1)

end PolyBound

open PolyBound MeasureTheory ModularGroup

lemma size_fd {z : ℍ} (hz : z ∈ fd) : size z ≤ 8 * z.im := by
  have h1 : 1 ≤ 2 * z.im := by
    nlinarith [three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
  have h2 : z.im⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ z.im_pos).mpr h1
  have h3 : ‖(z : ℂ)‖ ≤ 1/2 + z.im :=
    (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add hz.2 (abs_of_pos z.im_pos).le)
  rw [size,coe_im]
  linarith

open Filter Asymptotics
open ModularForm

lemma unslash (g : SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) (z : ℍ) :
    f (g • z) = denom g z ^ k * (f ∣[k] g) z := by
  rw [SL_slash_apply,zpow_neg]
  field_simp [denom_ne_zero]

variable {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic] {k : ℤ} (f : CuspForm G k)
variable {E : Type*} [NormedAddCommGroup E] {u : ℂ → E}

lemma decay_fd (d : ℕ) :
    ∃ B : ℝ, ∀ z ∈ fd, size z ^ d * ‖f z‖ ≤ B := by
  obtain ⟨c,hc,he⟩ := CuspFormClass.exp_decay_atImInfty' f
  have hf : ⇑f =O[atImInfty] fun z => z.im ^ (-(d:ℝ)) :=
    he.trans ((isLittleO_exp_neg_mul_rpow_atTop hc _).isBigO.comp_tendsto
      (show Tendsto im atImInfty atTop from tendsto_comap))
  obtain ⟨C,hC⟩ := exists_bound_fundamental_domain_of_isBigO (by fun_prop) hf
  refine ⟨8^d*C,fun z hz => ?_⟩
  have hc := hC z hz
  rw [Real.rpow_neg z.im_pos.le,Real.rpow_natCast] at hc
  have hs := zero_le_one.trans (size_ge z.2).1
  apply (mul_le_mul (pow_le_pow_left₀ hs (size_fd hz) d) hc (norm_nonneg _) (by positivity)).trans
  rw [mul_pow]
  field_simp [z.im_pos.ne']
  exact le_rfl

open Matrix.SpecialLinearGroup ConjAct
open scoped Pointwise

lemma decay_smul_fd (hu : PolyBound u) (g : SL(2, ℤ)) :
    ∃ B : ℝ, ∀ z ∈ fd, ‖u ↑(g • z)‖ * ‖f (g • z)‖ ≤ B := by
  obtain ⟨C,hC,d,hd⟩ := ((hu.comp_smul g).norm.mul (denom_zpow g k).norm).bound
  have : (toConjAct (g : GL (Fin 2) ℝ)⁻¹ • G).IsArithmetic := by
    simpa [(show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl), map_inv, map_mapGL]
      using! Subgroup.IsArithmetic.conj G (mapGL ℚ g)⁻¹
  obtain ⟨B,hB⟩ := decay_fd (CuspForm.translate f g) d
  refine ⟨C * B,fun z hz => ?_⟩
  have hu := (le_abs_self _).trans (hd _ z.2)
  beta_reduce at hu
  rw [up_coe] at hu
  rw [unslash g k f, norm_mul, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB z hz) hC

lemma decay {Γ : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ) (hu : PolyBound u) :
    ∃ B : ℝ, ∀ z ∈ F.carrier, ‖u z‖ * ‖f z‖ ≤ B := by
  choose C hC using decay_smul_fd f hu
  obtain ⟨S,hS⟩ := F.covered
  obtain ⟨B,hB⟩ := (S.finite_toSet.image C).bddAbove
  refine ⟨B,fun z hz => ?_⟩
  obtain ⟨g,hg,x,hx,rfl⟩ := Set.mem_iUnion₂.mp (hS hz)
  exact (hC g x hx).trans (hB ⟨g,hg,rfl⟩)

/-- Absolute integrability from a global polynomial majorant times a cusp form. -/
lemma integrable_of_decay {Γ : Subgroup SL(2, ℤ)} (F : SiegelDomain Γ)
    {g : ℍ → E} (hg : Continuous g) {c : ℂ → ℝ} (hc : PolyBound c)
    (h : ∀ z : ℍ, ‖g z‖ ≤ c z * ‖f z‖) : IntegrableOn g F.carrier := by
  obtain ⟨B,hB⟩ := decay f F hc
  refine (integrable_const B).mono' hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem F.measurableSet] with z hz
  exact (h z).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans (hB z hz))

lemma PolyBound.bound_fd (hu : PolyBound u) :
    ∃ C : ℝ, ∃ d : ℕ, ∀ z ∈ fd, ‖u z‖ ≤ C * z.im ^ d := by
  obtain ⟨C,hC,d,hd⟩ := hu.bound
  refine ⟨C * 8 ^ d,d,fun z hz => (hd _ z.2).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (size_ge z.2).1) (size_fd hz) d) hC

/-! ## Positivity for other weights -/

open scoped ComplexOrder

/-- As for `petr_pos` but positive functions in general. -/
lemma symmetricMean_pos (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (h : ℍ → ℂ) (hc : Continuous h) (hb : ∃ C, ∀ z, ‖h z‖ ≤ C)
    (hi : ∀ g ∈ Γ, ∀ z, h (g • z) = h z)
    (hn : ∀ z, 0 ≤ h z) (hne : h ≠ 0) :
    0 < symmetricMean h := by
  let a z := (h z).re
  have e (z) : h z = (a z : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hn z)).2.symm
  obtain ⟨Δ,l,j,⟨F⟩⟩ := exists_refinement Γ
  rw [symmetricMean_spec Δ F h hc hb (fun g hg => hi g (l hg)),
    funext e, integral_complex_ofReal, ← Complex.ofReal_div]
  obtain ⟨C,hC⟩ := hb
  have hint : IntegrableOn h F.carrier :=
    (integrable_const C).mono' hc.aestronglyMeasurable (.of_forall hC)
  suffices ht : 0 < ∫ z in F.carrier, a z from by exact_mod_cast div_pos ht F.pos
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun z => (Complex.nonneg_iff.mp (hn z)).1) hint.re).mpr
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
  have ca : Continuous a := Complex.continuous_re.comp hc
  have az : z ∈ Function.support a := by
    rw [Function.mem_support]
    exact fun he => hz (by rw [e, he]; simp)
  have hp := ca.isOpen_support.measure_pos volume ⟨z,az⟩
  refine pos_iff_ne_zero.mpr (fun h0 => hp.ne'
    (F.fundamental.measure_zero_of_invariant _ ?_ h0))
  intro g
  ext w
  have ae : a (g⁻¹ • w) = a w :=
    congrArg Complex.re (hi _ (l (g⁻¹).prop) w)
  rw [← inv_inv g, Set.mem_inv_smul_set_iff, Function.mem_support, Function.mem_support, ae]

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
