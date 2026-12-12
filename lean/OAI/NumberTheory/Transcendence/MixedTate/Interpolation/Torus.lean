module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Lattice
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Torus and Fourier preliminaries for sampling

We use additive notation for the frequency torus, in integral dual
coordinates. Pair with algebraic integers by `bracket` (circle-valued
pairing) and `wave` (corresponding complex phase). Also work with real
frequencies and the real-valued pairing `frequency` with archimedean space.

We will need to pull back frequencies along multiplication by a ring
element (`pull`, `bend`).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

open scoped ComplexConjugate Real

abbrev Freq (F : Type) [Field F] [NumberField F] := UnitAddTorus (Iota F)

def wrap : Vec F →+ Freq F where
  toFun v i := v i
  map_add' _ _ := funext fun _ => AddCircle.coe_add _ _ _
  map_zero' := funext fun _ => AddCircle.coe_zero _

def principal (ξ : Freq F) : Vec F :=
  fun i => (AddCircle.equivIco 1 (- (1/2)) (ξ i)).val

@[simp] theorem wrap_principal (ξ : Freq F) : wrap (principal ξ) = ξ :=
  funext fun _ => AddCircle.coe_equivIco

theorem norm_wrap_le (v : Vec F) : ‖wrap v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonempty _).mpr fun i =>
    le_trans QuotientAddGroup.norm_mk_le_norm (norm_le_pi_norm v i)

theorem norm_wrap {v : Vec F} (h : ‖v‖ ≤ 1/2) : ‖wrap v‖ = ‖v‖ := by
  refine le_antisymm (norm_wrap_le v) ((pi_norm_le_iff_of_nonempty _).mpr fun i => ?_)
  have he : ‖wrap v i‖ = ‖v i‖ :=
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by
      rw [abs_one]; exact (norm_le_pi_norm v i).trans h)
  rw [← he]; exact norm_le_pi_norm _ _

theorem principal_wrap {v : Vec F} (h : ‖v‖ < 1/2) : principal (wrap v) = v := by
  refine funext fun i => AddCircle.equivIco_coe_of_mem ?_
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_le_of_lt (norm_le_pi_norm v i) h)
  exact ⟨h₁.le,by linarith⟩

theorem norm_principal_le (ξ : Freq F) : ‖principal ξ‖ ≤ 1/2 := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => abs_le.mpr ?_
  have h : principal ξ i ∈ Set.Ico (-(1/2)) (-(1/2)+1) := Subtype.property _
  exact ⟨h.1,h.2.le.trans (by norm_num)⟩

@[simp] theorem norm_principal (ξ : Freq F) : ‖principal ξ‖ = ‖ξ‖ := by
  rw [← norm_wrap (norm_principal_le _),wrap_principal]

@[simp] theorem wrap_realVec (n : Lat F) : wrap (realVec n) = 0 :=
  funext fun i => (AddCircle.coe_eq_zero_iff 1).mpr ⟨n i,by simp⟩

theorem wrap_zero {v : Vec F} (h : wrap v = 0) : ∃ n : Lat F, realVec n = v := by
  choose n hn using (fun i => (AddCircle.coe_eq_zero_iff 1).mp (congrFun h i))
  exact ⟨n,funext fun i => by simpa using hn i⟩

/-! ## Characters and pullback -/

def bracket : Freq F ≃ₗ[ℤ] (𝓞 F →ₗ[ℤ] UnitAddCircle) :=
  (RingOfIntegers.basis F).constr ℤ

theorem bracket_eq (ξ : Freq F) (x : 𝓞 F) :
    bracket ξ x = ∑ i, coord x i • ξ i :=
  Module.Basis.constr_apply_fintype ..

def wave (ξ : Freq F) (x : 𝓞 F) : ℂ := AddCircle.toCircle (bracket ξ x)

@[simp] theorem norm_wave (ξ : Freq F) (x) : ‖wave ξ x‖ = 1 := by simp [wave]

@[simp] theorem wave_zero (ξ : Freq F) : wave ξ 0 = 1 := by simp [wave]

@[simp] theorem wave_zero_left (x : 𝓞 F) : wave 0 x = 1 := by simp [wave]

theorem wave_add (ξ : Freq F) (x y) : wave ξ (x+y) = wave ξ x * wave ξ y := by
  simp [wave,AddCircle.toCircle_add]

theorem wave_add_left (ξ η : Freq F) (x) : wave (ξ+η) x = wave ξ x * wave η x := by
  simp [wave,AddCircle.toCircle_add]

theorem wave_neg (ξ : Freq F) (x) : wave ξ (-x) = conj (wave ξ x) := by
  rw [wave,map_neg,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]; rfl

theorem wave_sum (ξ : Freq F) {ι : Type*} (s : Finset ι) (x : ι → 𝓞 F) :
    wave ξ (∑ i ∈ s, x i) = ∏ i ∈ s, wave ξ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [sum_insert hi,prod_insert hi,wave_add,ih]

theorem wave_eq_one (ξ : Freq F) (x) :
    wave ξ x = 1 ↔ bracket ξ x = 0 := by
  rw [← (AddCircle.injective_toCircle one_ne_zero).eq_iff,AddCircle.toCircle_zero]
  exact ⟨fun h => Subtype.ext h, fun h => by simp [wave,h]⟩

theorem freq_zero {ξ : Freq F} (h : ∀ x, wave ξ x = 1) : ξ = 0 :=
  bracket.injective (by rw [map_zero]; exact LinearMap.ext fun x => (wave_eq_one ..).mp (h x))

def pull (a : 𝓞 F) : Freq F →+ Freq F where
  toFun ξ := bracket.symm ((bracket ξ).comp (Algebra.lmul ℤ _ a))
  map_zero' := by simp
  map_add' _ _ := by simp [LinearMap.add_comp]

theorem bracket_pull (a : 𝓞 F) (ξ : Freq F) (x) :
    bracket (pull a ξ) x = bracket ξ (a*x) := by simp [pull]

theorem wave_pull (a : 𝓞 F) (ξ : Freq F) (x) :
    wave (pull a ξ) x = wave ξ (a*x) := by simp [wave,bracket_pull]

theorem pull_add (a b : 𝓞 F) (ξ : Freq F) :
    pull (a+b) ξ = pull a ξ + pull b ξ := by
  refine bracket.injective (LinearMap.ext fun x => ?_)
  simp [bracket_pull,add_mul]

theorem pull_mul (a b : 𝓞 F) (ξ : Freq F) :
    pull (a*b) ξ = pull a (pull b ξ) := by
  refine bracket.injective (LinearMap.ext fun x => ?_)
  rw [bracket_pull,bracket_pull,bracket_pull,mul_comm a b,mul_assoc]

theorem pull_comm (a b : 𝓞 F) (ξ : Freq F) :
    pull a (pull b ξ) = pull b (pull a ξ) := by
  rw [← pull_mul,← pull_mul,mul_comm]

theorem pull_one (ξ : Freq F) : pull 1 ξ = ξ :=
  bracket.injective (LinearMap.ext fun _ => by rw [bracket_pull,one_mul])

theorem pull_nat (n : ℕ) (ξ : Freq F) : pull (n : 𝓞 F) ξ = n • ξ := by
  refine bracket.injective (LinearMap.ext fun x => ?_)
  rw [bracket_pull,← nsmul_eq_mul,map_nsmul,map_nsmul]
  rfl

theorem kernel_Nm {a : 𝓞 F} {ξ : Freq F} (h : pull a ξ = 0) :
    Nm a • ξ = 0 := by
  obtain ⟨b,hb⟩ := dvd_Nm a
  rw [← pull_nat,hb,mul_comm,pull_mul,h,map_zero]

theorem kernel_zero {a b : 𝓞 F} (h : IsCoprime a b)
    {ξ : Freq F} (ha : pull a ξ = 0) (hb : pull b ξ = 0) :
    ξ = 0 := by
  obtain ⟨_,_,e⟩ := h
  rw [← pull_one ξ, ← e, pull_add,pull_mul,pull_mul,ha,hb,map_zero,map_zero,add_zero]

theorem wave_one_of_dvd {n : ℕ} {ξ : Freq F}
    (h : n • ξ = 0) {x : 𝓞 F} (hx : (n : 𝓞 F) ∣ x) :
    wave ξ x = 1 := by
  obtain ⟨y,rfl⟩ := hx
  rw [← wave_pull,pull_nat,h,wave_zero_left]

@[fun_prop] theorem continuous_wave (x : 𝓞 F) : Continuous (wave · x) := by
  simp only [wave,bracket_eq]
  exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (by fun_prop))

/-! ## Real frequencies -/

def phase (x : ℝ) : ℂ := Circle.exp (2*π*x)

theorem phase_add (x y) : phase (x+y) = phase x * phase y := by
  rw [phase,mul_add,Circle.exp_add,Circle.coe_mul]; rfl

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem norm_phase (x) : ‖phase x‖ = 1 := by simp [phase,-Circle.coe_exp]

theorem phase_neg (x) : phase (-x) = conj (phase x) := by
  rw [phase,mul_neg,Circle.exp_neg,Circle.coe_inv_eq_conj]; rfl

@[fun_prop] theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

theorem phase_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    phase (∑ i ∈ s, x i) = ∏ i ∈ s, phase (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

theorem phase_bound (x y) : ‖phase x - phase y‖ ≤ 2*π*|x-y| := by
  rw [show phase x - phase y = (phase (x-y)-1) * phase y by
    rw [sub_mul,one_mul, ← phase_add, sub_add_cancel],
    norm_mul,norm_phase,mul_one,phase,Circle.coe_exp,mul_comm _ Complex.I]
  apply le_trans Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

theorem phase_lower {x} (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖phase x - 1‖ := by
  rw [phase,Circle.coe_exp,mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*π*x/2 = π*x by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  have := Real.pi_pos
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin ?_) zero_le_two)
  · rw [abs_mul,abs_of_pos this]
    exact le_of_eq (by field_simp; ring)
  · rw [abs_mul,abs_of_pos this]
    exact (mul_le_mul_of_nonneg_left hx this.le).trans (le_of_eq (by ring))

theorem price_phase (x y : Fam ℝ) : ‖phase x - phase y‖ ≪[base] x - y :=
  Price.trans (.of_norm_le (always (phase_bound ..))) ((Price.refl _).abs.const_mul _)

theorem bracket_wrap (v : Vec F) (x : 𝓞 F) :
    bracket (wrap v) x = ((∑ i, (coord x i : ℝ) * v i : ℝ) : UnitAddCircle) := by
  let φ : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  rw [bracket_eq]
  change _ = φ _
  rw [map_sum]
  exact sum_congr rfl fun _ _ => by rw [← zsmul_eq_mul,map_zsmul]; rfl

theorem wave_wrap (v : Vec F) (x : 𝓞 F) :
    wave (wrap v) x = phase (∑ i, coord x i * v i) := by
  rw [wave,bracket_wrap,AddCircle.toCircle_apply_mk,div_one]
  rfl

section
variable [IsTotallyComplex F]

def freqBasis : Module.Basis (Iota F) ℝ (Arch F) :=
  (Pi.basisFun ℝ _).map vectors.symm.toLinearEquiv

def frequency : Vec F ≃L[ℝ] (Arch F →L[ℝ] ℝ) :=
  ((freqBasis.constr ℝ).trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem frequency_eq (v : Vec F) (u : Arch F) :
    frequency v u = ∑ i, vectors u i * v i := by
  change freqBasis.constr ℝ v u = _
  rw [Module.Basis.constr_apply_fintype]
  simp [freqBasis]

theorem bracket_wrap' (v : Vec F) (x : 𝓞 F) :
    bracket (wrap v) x = (frequency v (im x) : UnitAddCircle) := by
  simp [bracket_wrap,frequency_eq]

theorem wave_wrap' (v : Vec F) (x : 𝓞 F) :
    wave (wrap v) x = phase (frequency v (im x)) := by simp [wave_wrap,frequency_eq]

attribute [irreducible] frequency

private theorem price_clm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fam (E →L[ℝ] ℝ)) (x : Fam E) :
    f x ≪[base] ‖f‖ * ‖x‖ :=
  Price.of_abs_le (always (f.le_opNorm x))

private theorem price_dual {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : G ≃L[ℝ] (E →L[ℝ] ℝ)) (v : Fam G) (u : Fam E) :
    e v u ≪[base] ‖v‖ * ‖u‖ :=
  (price_clm (e v) u).trans ((comparable_map e v).1.mul (.refl _))

theorem price_frequency (v : Fam (Vec F)) (u : Fam (Arch F)) :
    frequency v u ≪[base] ‖v‖ * ‖u‖ :=
  price_dual (G := Vec F) (E := Arch F) (frequency (F:=F)) v u

/-- Pull real frequencies back by multiplication. -/
def bend (a : Arch F) (v : Vec F) :=
  frequency.symm ((frequency v).comp (ContinuousLinearMap.mul ℝ _ a))

theorem frequency_bend (a : Arch F) (v : Vec F) (u) :
    frequency (bend a v) u = frequency v (a*u) := by simp [bend]

theorem bend_cancel {a b : Arch F} (he : b*a=1) (v : Vec F) :
    bend a (bend b v) = v :=
  frequency.injective (ContinuousLinearMap.ext fun _ => by
    rw [frequency_bend,frequency_bend,← mul_assoc,he,one_mul])

theorem pull_wrap (a : 𝓞 F) (v : Vec F) :
    pull a (wrap v) = wrap (bend (im a) v) :=
  bracket.injective (LinearMap.ext fun x => by
    rw [bracket_pull,bracket_wrap',bracket_wrap',map_mul,frequency_bend])

private theorem price_bend_aux {E G : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : G ≃L[ℝ] (E →L[ℝ] ℝ)) (a : Fam E) (v : Fam G) :
    ‖e.symm ((e v).comp (ContinuousLinearMap.mul ℝ _ a))‖ ≪[base] ‖v‖ * ‖a‖ :=
  (comparable_map e.symm _).1.trans (Price.trans
    (.of_norm_le (always ((e v).opNorm_comp_le _)))
    ((comparable_map e v).1.mul (.of_norm_le (always
      (ContinuousLinearMap.opNorm_mul_apply_le ..)))))

theorem price_bend (a : Fam (Arch F)) (v : Fam (Vec F)) :
    ‖bend a v‖ ≪[base] ‖v‖ * ‖a‖ :=
  price_bend_aux (E := Arch F) (G := Vec F) (frequency (F:=F)) a v

theorem comparable_bend_unit (a : Fam (Arch F))
    (ha : ‖a‖ ≪[base] 1) (ha' : ‖a⁻¹‖ ≪[base] 1) (hu : Ev (a * a⁻¹ = 1))
    (v : Fam (Vec F)) :
    ‖bend a v‖ ≍[base] ‖v‖ := by
  have hi := (price_bend a⁻¹ (bend a v)).congr_left
    (hu.mono fun _ hi => congrArg norm (bend_cancel hi v))
  price [hi,ha,ha',price_bend a v]

theorem price_pull (a : Fam (𝓞 F)) (ξ : Fam (Freq F)) :
    ‖pull a ξ‖ ≪[base] ‖ξ‖ * ‖im a‖ := by
  have h : Ev (‖pull a ξ‖ ≤ ‖bend (im a) (principal ξ)‖) := always (by
    intro
    simpa only [← pull_wrap,wrap_principal] using norm_wrap_le (bend (im a) (principal ξ)))
  exact (Price.of_norm_le h).trans (by simpa using price_bend (im a) (principal ξ))

/-- Inverse branch with small norm. -/
def sectionFreq (a : 𝓞 F) (ξ : Freq F) : Freq F :=
  wrap (bend (im a)⁻¹ (principal ξ))

theorem pull_section {a : 𝓞 F} (ha : a ≠ 0) (ξ) :
    pull a (sectionFreq a ξ) = ξ := by
  rw [sectionFreq,pull_wrap,bend_cancel,wrap_principal]
  exact funext fun w => inv_mul_cancel₀ (im_ne ha w)

/-- If pull is close to η, input is close to some lift of η. -/
theorem Balanced.approx_lift {a : Fam (𝓞 F)} {r : Fam ℝ} (h : Balanced a r)
    (ξ η : Fam (Freq F)) :
    ∃ ζ : Fam (Freq F), Ev (pull a ζ = η) ∧
      ‖ξ - ζ‖ ≪[base] ‖pull a ξ - η‖ / r := by
  let θ : Fam (Freq F) := pull a ξ - η
  refine ⟨ξ - sectionFreq a θ, h.ne.mono (fun _ hi => by
    rw [map_sub,pull_section hi]; simp [θ]), ?_⟩
  simp only [sub_sub_cancel,sectionFreq,div_eq_mul_inv]
  refine Price.trans (.of_norm_le (always (norm_wrap_le _)))
    ((price_bend _ _).trans ?_)
  simp only [norm_principal]
  exact Price.mul (.refl _) h.im_inv

theorem Balanced.approx_kernel {a : Fam (𝓞 F)} {r : Fam ℝ} (h : Balanced a r)
    (ξ : Fam (Freq F)) :
    ∃ ζ : Fam (Freq F), Ev (pull a ζ = 0) ∧
      ‖ξ - ζ‖ ≪[base] ‖pull a ξ‖ / r := by
  simpa only [sub_zero] using h.approx_lift ξ 0

end

/-! ## Finite frequency grids -/

open Classical in
def circleMesh (n : ℕ) : Finset UnitAddCircle :=
  if _ : NeZero n then (univ : Finset (ZMod n)).map ⟨_,ZMod.toAddCircle_injective n⟩ else ∅

def mesh (F : Type) [Field F] [NumberField F] (n : ℕ) : Finset (Freq F) :=
  Fintype.piFinset fun _ => circleMesh n

variable {n : ℕ}

theorem mem_circleMesh (hn : 0 < n) {θ : UnitAddCircle} :
    θ ∈ circleMesh n ↔ n • θ = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [circleMesh,dite_eq_left ‹NeZero n›,Finset.mem_map]
  constructor
  · rintro ⟨a,-,rfl⟩
    change n • ZMod.toAddCircle a = _
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  · intro h
    obtain ⟨a,-,he⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp h
    exact ⟨a,mem_univ _,by simpa [ZMod.toAddCircle_natCast] using he⟩

theorem mem_mesh (hn : 0 < n) {ξ : Freq F} :
    ξ ∈ mesh F n ↔ n • ξ = 0 := by
  rw [mesh,Fintype.mem_piFinset]
  simp only [mem_circleMesh hn, funext_iff, Pi.smul_apply, Pi.zero_apply]

theorem card_circleMesh (n : ℕ) : #(circleMesh n) = n := by
  rw [circleMesh]
  split
  · simp [ZMod.card]
  · rw [card_empty]
    exact (not_ne_iff.mp (fun h => ‹¬ NeZero n› ⟨h⟩)).symm

@[simp] theorem card_mesh (n : ℕ) : #(mesh F n) = n ^ dim F := by
  rw [mesh,Fintype.card_piFinset,prod_const,card_univ,card_circleMesh]
  rfl

theorem zero_mem_mesh (hn : 0 < n) : 0 ∈ mesh F n := (mem_mesh hn).mpr (smul_zero _)

/-- Divisible group section for positive integers, norm-small. -/
def divide (n : ℕ) (ξ : Freq F) : Freq F :=
  wrap ((n:ℝ)⁻¹ • principal ξ)

theorem nsmul_divide (hn : 0 < n) (ξ : Freq F) : n • divide n ξ = ξ := by
  rw [divide,← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ (by positivity),
    wrap_principal]

theorem divide_le (n : ℕ) (ξ : Freq F) : ‖divide n ξ‖ ≤ ‖ξ‖ / n := by
  apply (norm_wrap_le _).trans
  rw [norm_smul,norm_inv,norm_principal,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),
    div_eq_inv_mul]

def snap (n : ℕ) (ξ : Freq F) : Freq F := ξ - divide n (n • ξ)

theorem snap_mem (hn : 0 < n) (ξ : Freq F) : snap n ξ ∈ mesh F n := by
  rw [mem_mesh hn,snap,smul_sub,nsmul_divide hn,sub_self]

theorem snap_norm (n : ℕ) (ξ : Freq F) :
    ‖ξ - snap n ξ‖ ≤ (n:ℝ)⁻¹ := by
  rw [snap,sub_sub_cancel]
  apply (divide_le ..).trans
  rw [← one_div]
  exact div_le_div_of_nonneg_right
    (by simpa using (norm_principal_le (n • ξ)).trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (Nat.cast_nonneg _)

theorem norm_nsmul_small {ξ : Freq F} (h : n * ‖ξ‖ ≤ 1/2) :
    ‖n • ξ‖ = n * ‖ξ‖ := by
  have e : ‖n • principal ξ‖ = n * ‖ξ‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,norm_principal,Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [← e, ← norm_wrap (e.trans_le h),map_nsmul,wrap_principal]

theorem mesh_separate (hn : 0 < n) {ξ : Freq F} (hξ : n • ξ = 0)
    (h : n * ‖ξ‖ ≤ 1/2) : ξ = 0 := by
  simpa [hξ,hn.ne'] using (norm_nsmul_small h).symm

theorem test_dvd (hn : 0 < n) {x : 𝓞 F} (h : ∀ ξ ∈ mesh F n, wave ξ x = 1) :
    (n : 𝓞 F) ∣ x := by
  have : NeZero n := ⟨hn.ne'⟩
  apply (coord_dvd ..).mpr
  intro i
  let ξ : Freq F := Pi.single i (ZMod.toAddCircle (1 : ZMod n))
  have hξ : ξ ∈ mesh F n := by
    refine (mem_mesh hn).mpr (funext fun j => ?_)
    by_cases e : j = i
    · simp [ξ,e,← map_nsmul]
    · simp [ξ,e]
  have he := (wave_eq_one ..).mp (h ξ hξ)
  rw [bracket_eq,sum_eq_single_of_mem i (mem_univ _)
    (fun j _ hj => by simp [ξ,hj])] at he
  simpa [ξ,← map_zsmul,ZMod.intCast_zmod_eq_zero_iff_dvd] using he

open Classical in
/-- Character orthogonality on the mesh. -/
theorem orthogonality (hn : 0 < n) (x : 𝓞 F) :
    ∑ ξ ∈ mesh F n, wave ξ x = if (n : 𝓞 F) ∣ x then (n:ℂ) ^ dim F else 0 := by
  split
  · rename_i hx
    rw [sum_congr rfl (fun _ hξ => wave_one_of_dvd ((mem_mesh hn).mp hξ) hx)]
    simp
  · rename_i hx
    obtain ⟨η,hη,hne⟩ := not_forall₂.mp (mt (test_dvd hn) hx)
    apply eq_zero_of_mul_eq_self_left hne
    rw [mul_sum]
    refine sum_nbij' (η + ·) (· - η) ?_ ?_ ?_ ?_ ?_
    · intro ξ hξ
      rw [mem_mesh hn,smul_add,(mem_mesh hn).mp hη,(mem_mesh hn).mp hξ,zero_add]
    · intro ξ hξ
      rw [mem_mesh hn,smul_sub,(mem_mesh hn).mp hη,(mem_mesh hn).mp hξ,sub_self]
    · intro; simp
    · intro; simp
    · exact fun _ _ => (wave_add_left ..).symm

theorem parseval (hn : 0 < n)
    (s : Finset (𝓞 F)) (hi : ∀ x ∈ s, ∀ y ∈ s, (n:𝓞 F) ∣ x-y → x = y)
    (w : 𝓞 F → ℂ) :
    ∑ ξ ∈ mesh F n, ‖∑ x ∈ s, w x * wave ξ x‖ ^ 2 =
      (n:ℝ) ^ dim F * ∑ x ∈ s, ‖w x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  have term (ξ x y) :
      conj (w x * wave ξ x) * (w y * wave ξ y) =
        (conj (w x) * w y) * wave ξ (y-x) := by
    rw [map_mul, sub_eq_add_neg, wave_add,wave_neg]; ring
  simp_rw [map_sum, sum_mul, mul_sum,term]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,orthogonality hn]
  rw [sum_eq_single_of_mem x hx]
  · rw [ite_eq_left (by simp),mul_comm]
  · exact fun y hy h => by rw [ite_eq_right (mt (hi y hy x hx) h),mul_zero]

theorem mesh_crt {m} (hm : 0 < m) (hn : 0 < n) (h : m.Coprime n)
    {E : Type*} [AddCommMonoid E] (f : Freq F → E) :
    ∑ ξ ∈ mesh F (m*n), f ξ =
      ∑ ξ ∈ mesh F m, ∑ η ∈ mesh F n, f (ξ+η) := by
  classical
  let s := mesh F m ×ˢ mesh F n
  let g (p : Freq F × Freq F) := p.1+p.2
  have hi : Set.InjOn g s := by
    rintro ⟨x,y⟩ hp ⟨x',y'⟩ hp' e
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx',hy'⟩ := mem_product.mp hp'
    have eq : x - x' = y' - y := by change x+y=x'+y' at e; rw [sub_eq_sub_iff_add_eq_add,e,add_comm]
    simp only [mem_mesh hm,mem_mesh hn] at hx hx' hy hy'
    have h0 : x - x' = 0 := kernel_zero (cop_cast h)
      (by rw [pull_nat,smul_sub,hx,hx',sub_self])
      (by rw [eq,pull_nat,smul_sub,hy',hy,sub_self])
    exact Prod.ext (sub_eq_zero.mp h0) (sub_eq_zero.mp (eq.symm.trans h0)).symm
  have e : s.image g = mesh F (m*n) := by
    apply eq_of_subset_of_card_le
    · intro ξ hξ
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hξ
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      dsimp only [g]
      rw [mem_mesh (mul_pos hm hn),smul_add,mul_smul,smul_comm m n,
        (mem_mesh hm).mp hx, mul_smul,(mem_mesh hn).mp hy]
      simp
    · rw [card_image_iff.mpr hi]
      simp [s,mul_pow]
  rw [← e,sum_image hi]
  exact sum_product ..

/-! ## Nearest torsion of bounded order -/

open Classical in
def rationals (F : Type) [Field F] [NumberField F] (q : ℕ) :=
  (Icc 1 q).biUnion (mesh F)

theorem card_rationals (q : ℕ) : #(rationals F q) ≤ q ^ (dim F + 1) := by
  classical
  apply card_biUnion_le.trans
  simp only [card_mesh]
  apply (sum_le_card_nsmul _ _ (q ^ dim F)
    (fun _ hn => Nat.pow_le_pow_left (mem_Icc.mp hn).2 _)).trans
  simp [pow_succ']

theorem mem_rationals {q : ℕ} {ξ : Freq F} :
    ξ ∈ rationals F q ↔ 0 < addOrderOf ξ ∧ addOrderOf ξ ≤ q := by
  rw [rationals,mem_biUnion]
  constructor
  · rintro ⟨a,ha,hξ⟩
    obtain ⟨ha,hq⟩ := mem_Icc.mp ha
    have hd := addOrderOf_dvd_of_nsmul_eq_zero ((mem_mesh ha).mp hξ)
    exact ⟨Nat.pos_of_dvd_of_pos hd ha,(Nat.le_of_dvd ha hd).trans hq⟩
  · rintro ⟨ho,hq⟩
    exact ⟨_,mem_Icc.mpr ⟨ho,hq⟩,(mem_mesh ho).mpr (addOrderOf_nsmul_eq_zero _)⟩

theorem mem_rationals_of_killed {q m : ℕ} (hm : 0 < m) (hmq : m ≤ q) {ξ : Freq F}
    (hξ : m • ξ = 0) : ξ ∈ rationals F q := by
  rw [rationals,mem_biUnion]
  exact ⟨_,mem_Icc.mpr ⟨hm,hmq⟩,(mem_mesh hm).mpr hξ⟩

theorem ex_nearest {q} (hq : 0 < q) (ξ : Freq F) :
    ∃ η ∈ rationals F q, ∀ θ ∈ rationals F q, ‖ξ-η‖ ≤ ‖ξ-θ‖ :=
  exists_min_image _ (fun η => ‖ξ-η‖)
    ⟨0,mem_rationals_of_killed hq le_rfl (smul_zero _)⟩

/-- Nearest low-denominator frequency (used for tags). -/
def nearest (q : ℕ) (ξ : Freq F) :=
  if h : 0 < q then (ex_nearest h ξ).choose else 0

theorem nearest_mem {q} (hq : 0 < q) (ξ : Freq F) : nearest q ξ ∈ rationals F q := by
  rw [nearest,dite_eq_left hq]
  exact (ex_nearest hq ξ).choose_spec.1

theorem nearest_eq {q} {ξ θ : Freq F} (hθ : θ ∈ rationals F q)
    (h : (q:ℝ)^2 * ‖ξ-θ‖ ≤ 1/4) : nearest q ξ = θ := by
  obtain ⟨ho,hq⟩ := mem_rationals.mp hθ
  let η := nearest q ξ
  obtain ⟨ho',hq'⟩ := mem_rationals.mp (nearest_mem (ho.trans_le hq) ξ)
  have hn : ‖ξ-η‖ ≤ ‖ξ-θ‖ := by
    dsimp only [η]
    rw [nearest,dite_eq_left (ho.trans_le hq)]
    exact (ex_nearest (ho.trans_le hq) ξ).choose_spec.2 _ hθ
  change 0 < addOrderOf η at ho'
  refine sub_eq_zero.mp (mesh_separate (mul_pos ho ho') ?_ ?_)
  · rw [smul_sub,mul_smul,_root_.addOrderOf_nsmul_eq_zero,smul_zero,
      mul_comm,mul_smul,addOrderOf_nsmul_eq_zero,smul_zero,sub_self]
  · have h' : ‖η-θ‖ ≤ 2 * ‖ξ-θ‖ := by
      rw [show η-θ = (ξ-θ) - (ξ-η) by abel,two_mul]
      exact (norm_sub_le ..).trans (by gcongr)
    apply (mul_le_mul (show _ ≤ (q:ℝ)^2 by
      rw [sq]; exact_mod_cast Nat.mul_le_mul hq hq') h' (norm_nonneg _) (sq_nonneg _)).trans
    linarith

theorem nearest_ev {q : Fam ℕ} {ξ θ : Fam (Freq F)}
    (hθ : Ev (θ ∈ rationals F q)) (h : ↑q^2 * ‖ξ-θ‖ ≪≪[base] 1) :
    Ev (nearest q ξ = θ) :=
  (hθ.and (h.tendsto.eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))).mono
    fun _ hi => nearest_eq hi.1 hi.2

/-- Torsion of modest denominator. -/
structure Low (ξ : Fam (Freq F)) : Prop where
  pos : Ev (0 < addOrderOf ξ)
  order : ↑(addOrderOf ξ) ≪[modest] 1

theorem le_of_saving {a b : Fam ℕ} {C : Cut} (h : ↑a ≪≪[C] ↑b) : Ev (a ≤ b) := by
  filter_upwards [h.lt] with i hi
  simpa using hi.le

namespace Low
variable {ξ η : Fam (Freq F)}

theorem const {r : Freq F} (h : 0 < addOrderOf r) : Low r := ⟨always h,.const _⟩

theorem zero : Low (F:=F) 0 := const (by simp)

theorem killed {q : Fam ℕ} (hq : Ev (0 < q)) (h : Ev (q • ξ = 0))
    (hm : ↑q ≪[modest] 1) : Low ξ := by
  have he : Ev (0 < addOrderOf ξ ∧ addOrderOf ξ ≤ q) :=
    (hq.and h).mono fun _ hi => mem_rationals.mp
      (mem_rationals_of_killed hi.1 le_rfl hi.2)
  exact ⟨(ev_and.mp he).1, Price.trans (.of_le (always (Nat.cast_nonneg _))
    (he.mono fun _ hi => Nat.cast_le.mpr hi.2)) hm⟩

theorem congr (h : Low ξ) (e : Ev (ξ = η)) : Low η :=
  killed h.pos (e.mono fun _ hi => by rw [← hi, addOrderOf_nsmul_eq_zero]) h.order

theorem pull_low (h : Low ξ) (a : Fam (𝓞 F)) : Low (pull a ξ) :=
  killed h.pos (always (by intro; rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero])) h.order

theorem le (h : Low ξ) {q : Fam ℕ} (hq : 1 ≪≪[modest] ↑q) :
    Ev (addOrderOf ξ ≤ q) := le_of_saving (h.order.trans_saving hq)

theorem mem (h : Low ξ) {q : Fam ℕ} (hq : 1 ≪≪[modest] ↑q) :
    Ev (ξ ∈ rationals F q) :=
  (h.pos.and (h.le hq)).mono fun _ => mem_rationals.mpr

end Low

/-! ## Coding mesh points by nearest rational and integer offset

This will let us prove convergence of sums on growing meshes.
For mesh denominator `m`, code a mesh point by the nearest rational
`r` (with denominator bounded by cutoff `q`) and the integer parts
of the **offset** (`m` times the principal representative of
`ξ - r`).
-/

def offsetVec (m : ℕ) (ξ r : Freq F) := (m:ℝ) • principal (ξ-r)

def meshCode (m q : ℕ) (ξ : Freq F) : Freq F × Lat F :=
  (nearest q ξ, floorVec (offsetVec m ξ (nearest q ξ)))

def shift (m : ℕ) (r : Freq F) (v : Vec F) :=
  r + wrap ((m:ℝ)⁻¹ • v)

theorem shift_offset (hm : 0 < n) (ξ r : Freq F) :
    shift n r (offsetVec n ξ r) = ξ := by
  rw [shift,offsetVec, inv_smul_smul₀ (by positivity),wrap_principal,add_sub_cancel]

theorem meshCode_inj (hm : 0 < n) (q : ℕ) :
    Set.InjOn (meshCode (F:=F) n q) (mesh F n) := by
  intro ξ hξ η hη e
  obtain ⟨he,hf⟩ := Prod.mk.inj e
  rw [← he] at hf
  let r := nearest q ξ
  have hw : wrap (offsetVec n ξ r - offsetVec n η r) = 0 := by
    simp only [offsetVec,Nat.cast_smul_eq_nsmul,map_sub,map_nsmul,wrap_principal,smul_sub]
    rw [(mem_mesh hm).mp hξ,(mem_mesh hm).mp hη,sub_self]
  obtain ⟨a,ha⟩ := wrap_zero hw
  have eq : offsetVec n ξ r = offsetVec n η r + realVec a := by rw [ha,add_sub_cancel]
  rw [eq,floor_add] at hf
  have az : a = 0 := by simpa [r] using hf
  rw [az,map_zero,add_zero] at eq
  exact (shift_offset hm ξ r).symm.trans
    ((congrArg (shift n r) eq).trans (shift_offset hm η r))

/-- Fixed codes are attained for sufficiently divisible mesh and
sufficiently large but not too large cutoff. -/
theorem meshCode_fixed {m q : Fam ℕ}
    (hd : ∀ k : ℕ, 0 < k → Ev (k ∣ m))
    (hq : Large ↑q) (hm : ↑q^2 ≪≪[base] ↑m)
    (r : Freq F) (hr : 0 < addOrderOf r) (a : Lat F) :
    Ev (shift m r (realVec a) ∈ mesh F m ∧
        meshCode m q (shift m r (realVec a)) = (r,a)) := by
  let v : Fam (Vec F) := (m:ℝ)⁻¹ • realVec a
  let ξ : Fam (Freq F) := shift m r (realVec a)
  have hv : ‖v‖ ≪[base] (↑m)⁻¹ := by
    simp only [v,norm_smul,norm_inv,Real.norm_eq_abs]
    price
  have e : Ev (ξ-r = wrap v) := always (add_sub_cancel_left ..)
  have hrq : Ev (r ∈ rationals F q) :=
    (hq.ge (addOrderOf r)).mono fun _ hi => mem_rationals.mpr ⟨hr,Nat.cast_le.mp hi⟩
  have hdist : ‖ξ-r‖ ≪[base] ‖v‖ :=
    Price.of_norm_le (e.mono fun _ hi => by rw [hi]; exact norm_wrap_le _)
  have hnr := nearest_ev hrq (ξ:=ξ) (by price [hdist,hv,hm])
  have hsmall : Ev (‖v‖ < 1/2) := by price [hv,hq,hm]
  filter_upwards [hd _ hr,e,hnr,hsmall,hm.ne] with i hi he hnr hs hm
  have hv : (m:ℝ) • v = realVec a := smul_inv_smul₀ hm _
  constructor
  · have hm' : 0 < m := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hm)
    rw [shift,mem_mesh hm',smul_add,addOrderOf_dvd_iff_nsmul_eq_zero.mp hi,zero_add,
      ← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,hv,wrap_realVec]
  · change meshCode m q ξ = _
    rw [meshCode,hnr,offsetVec,he,principal_wrap hs,hv,floor_realVec]

theorem comparable_floor (v : Fam (Vec F)) :
    1 + ‖floorVec v‖ ≍[base] 1 + ‖v‖ := by
  have h : Ev (|‖v‖ - ‖floorVec v‖| ≤ 1) := always (by
    intro
    simpa only [norm_realVec] using (abs_norm_sub_norm_le ..).trans (floor_error v).le)
  constructor <;> apply price_base.mpr <;>
    refine ⟨2,zero_lt_two,h.mono fun _ hi => ?_⟩ <;>
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] <;>
    linarith [abs_le.mp hi,norm_nonneg v,norm_nonneg (floorVec v)]

/-- Chosen power of decay. -/
def smooth (F : Type) [Field F] [NumberField F] := dim F + 1

theorem decay_summable :
    Summable (fun n : Lat F => ((1 + ‖n‖) ^ smooth F)⁻¹) := by
  let f := (realVec (F:=F)).toIntLinearMap
  have hf : Isometry f := Isometry.of_dist_eq fun _ _ => by
    rw [dist_eq_norm,← map_sub, dist_eq_norm]; rfl
  let e := LinearEquiv.ofInjective f hf.injective
  have : DiscreteTopology f.range :=
    hf.isEmbedding.toHomeomorph.discreteTopology
  have hn : Module.finrank ℤ f.range < smooth F := by
    rw [← e.finrank_eq, Module.finrank_pi]
    exact Nat.lt_succ_self _
  refine ((ZLattice.summable_norm_pow_inv _ _ hn).comp_injective
    e.injective).of_norm_bounded_eventually ?_
  filter_upwards [eventually_cofinite_ne 0] with n h
  change ‖((1+‖n‖) ^ _)⁻¹‖ ≤ ‖n‖⁻¹ ^ _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← inv_pow]
  gcongr
  exact le_add_of_nonneg_left zero_le_one


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
