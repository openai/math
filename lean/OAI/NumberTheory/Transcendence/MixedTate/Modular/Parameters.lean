module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PureLinear
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Normalization
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.MulChar.Lemmas
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Parameters for modular regulators

Parameters passed around for defining the cycles, computing their regulator,
and normalizing.

Fixing an orbit `O` and index m (the desired L-value is at the
noncentral integer `n=m+2`), one constructs:

* an auxiliary level `M = N q`, with q prime;
* a unit `a` there, one modulo N, and a matrix `D` lifting it (diamond);
* coefficients `α u`, permuted by Galois in the expected way for
  cyclotomic coefficients.

In this file we introduce these parameters. Particular choices will give
**calibration**, meaning a computation in tests, as obtained via the Rankin
integral, implies the exact regulator formula; including finding the minus
generator and making a Fricke change of convention (μ to point) as needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open CongruenceSubgroup UpperHalfPlane
open Groups Matrix
open scoped ComplexConjugate MatrixGroups

theorem exists_cyclo (σ : GalC) (M : ℕ) [NeZero M] :
    ∃ v : (ZMod M)ˣ, ∀ z : ℂ, z ^ M = 1 → σ z = z ^ (v : ZMod M).val := by
  have h := (Complex.isPrimitiveRoot_exp M (NeZero.ne _)).card_rootsOfUnity
  exact ⟨modularCyclotomicCharacter ℂ h σ, fun z hz =>
    modularCyclotomicCharacter.spec ℂ h σ (rootsOfUnity.mkOfPowEq z hz).property⟩

structure Params (O : Orbit) where
  M : ℕ
  hM : 5 ≤ M
  q : ℕ
  prime : q.Prime
  M_eq : M = O.level * q
  a : ZMod M
  unit : IsUnit a
  a_one : (a.val : ZMod O.level) = 1
  D : Gamma0 M
  D_val : (D.val 1 1 : ZMod M) = a
  α : (ZMod M)ˣ → ℂ
  gal (σ : GalC) (v : (ZMod M)ˣ)
    (hv : ∀ z : ℂ, z ^ M = 1 → σ z = z ^ (v : ZMod M).val)
    (u : (ZMod M)ˣ) :
    σ (α u) = α (v * u)

variable {O : Orbit}

def Orbit.signed (O : Orbit) (m : ℕ) {M : ℕ} (a : ZMod M) (f : O) : ℂ :=
  f.val.J a - f.val.J (1 : ZMod M) +
    (-1 : ℂ)^m * (f.val.J (-a) - f.val.J (-1 : ZMod M))

namespace Params

variable (P : Params O)

instance : Fact (1 < P.M) := ⟨by have := P.hM; omega⟩

theorem level_dvd : O.level ∣ P.M := ⟨_, P.M_eq⟩

theorem aq : P.a * (P.q : ZMod P.M) = P.q := by
  rw [← sub_eq_zero, ← sub_one_mul]
  have h : (O.level : ℤ) ∣ (P.a.val : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, P.a_one, sub_self]
  obtain ⟨x, hx⟩ := h
  have e := congrArg (Int.cast : ℤ → ZMod P.M) hx
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_mul, ZMod.natCast_zmod_val] at e
  rw [e, mul_right_comm, ← Nat.cast_mul, ← P.M_eq, ZMod.natCast_self, zero_mul]

theorem D_mem : P.D.val ∈ Gamma1 O.level := by
  apply gamma1_of_gamma0 (gamma0_le P.level_dvd P.D.property)
  rw [← ZMod.cast_intCast P.level_dvd, P.D_val]
  simpa using P.a_one

theorem q_ne [GaloisTheory] : (P.q : ZMod P.M) ≠ 0 := by
  have h : 2 ≤ O.level := Orbit.level_eq O.rep ▸ GaloisTheory.level_ge_two O.rep.val
  rw [Ne, ZMod.natCast_eq_zero_iff]
  refine Nat.not_dvd_of_pos_of_lt P.prime.pos ?_
  rw [P.M_eq]
  exact lt_mul_of_one_lt_left P.prime.pos h

theorem a_ne : P.a ≠ 0 := P.unit.ne_zero

/-- λ_f, trace coefficient. -/
def coeff (f : O) : ℂ :=
  ∑ u, P.α u * (f.val.eps (u : ZMod P.M).val)⁻¹

/-- Signed modular symbol in the Rankin formula. -/
def J (m : ℕ) : O → ℂ := O.signed m P.a

/-- The formula in μ-model tests. -/
def Readout {m : ℕ} {V : RSys ⊥ HT O.Ax}
    (W : PureWitness O m V) (r : ℚ) (u : O.Ax → ℂ) : Prop :=
  ∀ f : O,
    (W.test *ᵥ (u - O.c.val *ᵥ u)) f =
      (r : ℂ) * tau ^ wt m * P.coeff f * O.L m f * P.J m f

/-- The change to the point-model convention. -/
def Reindex {m : ℕ} {V : RSys ⊥ HT O.Ax} (W W' : PureWitness O m V) : Prop :=
  ∀ f : O, W'.test f = (-f.val.w) • W.test (O.bar f)

/-- Calibration: a readout implies the exact formula in ML normalization,
with suitable minus generator. -/
def Calibrated (m : ℕ) : Prop :=
  ∀ (V : RSys ⊥ HT O.Ax) (W : PureWitness O m V), W.MuModel →
    ∃ W' : PureWitness O m V, W'.PointModel ∧ Reindex W W' ∧
      ∀ r : ℚ, r ≠ 0 → ∃ x, W'.MinusGenerator x ∧
        ∀ u : O.Ax → ℂ, P.Readout W r u → W'.ExactFormula x u

end Params

/-- Assembly node. -/
def Calibration : Prop :=
  ∀ (O : Orbit) (m : ℕ), ∃ P : Params O, P.Calibrated m

/-! ### Choosing the cyclotomic coefficients -/

private theorem exists_root_coefficient {M : ℕ} [NeZero M]
    (d : (ZMod M)ˣ → ℂ) (hd : d 1 ≠ 0) :
    ∃ z : ℂ, z ^ M = 1 ∧
      ∑ u : (ZMod M)ˣ, z ^ (u : ZMod M).val * d u ≠ 0 := by
  let h (u : (ZMod M)ˣ) : rootsOfUnity M ℂ →* ℂ :=
    { toFun := fun z => z.val.val ^ (u : ZMod M).val
      map_one' := one_pow _
      map_mul' := fun _ _ => mul_pow .. }
  have hi : Function.Injective h := by
    have hp := Complex.isPrimitiveRoot_exp M (NeZero.ne _)
    intro u v e
    refine Units.ext (ZMod.val_injective M (hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_))
    exact DFunLike.congr_fun e (rootsOfUnity.mkOfPowEq _ hp.pow_eq_one)
  by_contra! hf
  refine hd (Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom _ _).comp h hi)
    d (funext fun z => ?_) 1)
  rw [Finset.sum_apply, Pi.zero_apply, ← hf z.val.val (congrArg Units.val z.property)]
  exact Finset.sum_congr rfl fun u _ => mul_comm ..

namespace Params

theorem create (m : ℕ) {M q : ℕ} (hM : 5 ≤ M) (hq : q.Prime) (he : M = O.level * q)
    {a : ZMod M} (ha : IsUnit a) (h1 : (a.val : ZMod O.level) = 1) (f : O) :
    ∃ P : Params O, P.J m = O.signed m a ∧ P.coeff f ≠ 0 := by
  have : Fact (1 < M) := ⟨by omega⟩
  obtain ⟨D, hD, hD'⟩ := diamond_lift a ha
  obtain ⟨z, hz, h⟩ := exists_root_coefficient (M := M)
    (fun u => (f.val.eps (u : ZMod M).val)⁻¹) (by rw [Units.val_one, ZMod.val_one]; simp)
  refine ⟨⟨M, hM, q, hq, he, a, ha, h1, ⟨D, hD⟩, hD', fun u => z ^ (u : ZMod M).val, ?_⟩, rfl, h⟩
  intro σ v hv u
  rw [map_pow, hv _ hz, ← pow_mul, Units.val_mul, ZMod.val_mul]
  generalize v.val.val * u.val.val = b
  nth_rw 1 [← Nat.mod_add_div b M]
  rw [pow_add, pow_mul, hz, one_pow, mul_one]

variable (P : Params O)

theorem level_dvd' (f : O) : f.val.level ∣ P.M :=
  Orbit.level_eq f ▸ P.level_dvd

private def ε (f : O) : (ZMod P.M)ˣ →* ℂ :=
  (f.val.eps.toMonoidHom.comp (ZMod.castHom (P.level_dvd' f) _).toMonoidHom).comp
    (Units.coeHom _)

private theorem ε_eq (f : O) (u : (ZMod P.M)ˣ) :
    P.ε f u = f.val.eps (u : ZMod P.M).val := by
  rw [ZMod.natCast_val]; rfl

variable [GaloisTheory]

private theorem ε_gal (σ : Gal(ℂ/ℚ)) (f : O) (u : (ZMod P.M)ˣ) :
    σ (P.ε f u) = P.ε (O.gal σ f) u := by
  rw [ε_eq, ε_eq, Orbit.gal_val]
  exact (by simpa only [Int.cast_natCast] using
    (GaloisTheory.gal_eps σ f.val (u : ZMod P.M).val).symm)

private theorem ε_bar (f : O) (u : (ZMod P.M)ˣ) :
    P.ε (O.bar f) u = (P.ε f u)⁻¹ := by
  rw [Orbit.bar, ← ε_gal, ε_eq]
  change star _ = _
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]

omit [GaloisTheory] in
private theorem ε_ne (f : O) (u : (ZMod P.M)ˣ) : P.ε f u ≠ 0 :=
  ((Group.isUnit u).map (P.ε f)).ne_zero

private theorem gal_coeff (σ : Gal(ℂ/ℚ)) (v : (ZMod P.M)ˣ)
    (hv : ∀ z : ℂ, z ^ P.M = 1 → σ z = z ^ (v : ZMod P.M).val)
    (f : O) :
    σ (P.coeff f) = P.ε (O.gal σ f) v * P.coeff (O.gal σ f) := by
  rw [coeff, coeff, map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun u => ?_)
  have e : σ (P.α u) = P.α (v*u) := P.gal σ.toRingEquiv v hv u
  rw [map_mul, map_inv₀, e, ← ε_eq, ε_gal, Equiv.coe_mulLeft, ← ε_eq, map_mul]
  field_simp [ε_ne]

end Params

variable [GaloisTheory] [FrickeTheory]

theorem Orbit.gal_bar (σ : Gal(ℂ/ℚ)) (f : O) :
    O.gal σ (O.bar f) = O.bar (O.gal σ f) := by
  refine Orbit.Member.ext ?_
  rw [bar_val, gal_val, bar_val, gal_val, FrickeTheory.gal_bar]

theorem Orbit.gal_w (σ : Gal(ℂ/ℚ)) (k : ℕ) (f : O)
    (hu : ∀ z : ℂ, z ^ O.level = 1 → σ z = z ^ k) :
    σ f.val.w = ((O.gal σ f).val.eps k)⁻¹ * (O.gal σ f).val.w := by
  rw [gal_val]
  exact FrickeTheory.gal_w _ _ _ (level_eq f ▸ hu)

namespace Params

variable (P : Params O) (m : ℕ)

private theorem gal_regFactor (σ : Gal(ℂ/ℚ)) (v : (ZMod P.M)ˣ)
    (hv : ∀ z : ℂ, z ^ P.M = 1 → σ z = z ^ (v : ZMod P.M).val)
    (f : O) :
    σ (f.val.regFactor m) =
      (P.ε (O.gal σ f) v)⁻¹ * (O.gal σ f).val.regFactor m := by
  have hu (z : ℂ) (hz : z ^ O.level = 1) : σ z = z ^ (v : ZMod P.M).val :=
    hv z (by rw [P.M_eq, pow_mul, hz, one_pow])
  simp only [Newform.regFactor, Orbit.level_eq, map_mul, Orbit.gal_w _ _ _ hu, ε_eq,
    map_pow, map_natCast, mul_assoc]

private theorem ratio_gal (r : ℚ) :
    O.Equivariant (fun f => r / 2 * (P.coeff f / (O.bar f).val.regFactor m)) := by
  intro σ f
  obtain ⟨v, hv⟩ := exists_cyclo σ.toRingEquiv P.M
  rw [map_mul, map_div₀, map_ratCast, map_ofNat, map_div₀,
    P.gal_coeff σ v hv, P.gal_regFactor m σ v hv, Orbit.gal_bar, ε_bar, inv_inv,
    mul_div_mul_left _ _ (P.ε_ne _ _)]

/-! ### Choosing the generator

Suppose the signed symbol J is a period vector. We can absorb cyclotomic
factors and rational constants into a new rational minus generator.
-/

omit [GaloisTheory] [FrickeTheory] in
private theorem realize
    (hJ : P.J m ∈ O.lattice)
    (hreal : ∀ f, conj (P.J m f) = (-1)^m * P.J m (O.bar f))
    {V : RSys ⊥ HT O.Ax} (W : PureWitness O m V) :
    ∃ y : O → ℂ, IsRationalPoint ℚ y ∧ W.testMinus *ᵥ y = P.J m := by
  obtain ⟨x, hx, e⟩ := W.lattice_iff.mp hJ
  have ea : W.antiTest *ᵥ x = - P.J m := by
    funext g
    obtain ⟨f, rfl⟩ := O.bar.surjective g
    have h := W.conj_test x f
    rw [e, hreal, pow_succ, hx _ (.rat _), mul_assoc] at h
    rw [Pi.neg_apply, mul_left_cancel₀ (by simp) h]
    simp
  refine ⟨x ∘ Sum.inr, fun σ hσ => funext fun i => congrFun (hx σ hσ) (.inr i), ?_⟩
  rw [W.test_signs] at e
  rw [W.antiTest_signs] at ea
  funext f
  have hp := congrFun e f
  have hm := congrFun ea f
  rw [Pi.add_apply] at hp
  rw [Pi.sub_apply, Pi.neg_apply] at hm
  linear_combination hp / 2 - hm / 2

variable {P m} {V : RSys ⊥ HT O.Ax} {W W' : PureWitness O m V}

omit [GaloisTheory] [FrickeTheory] in
private theorem reindex_minus (h : Reindex W W')
    (y : O → ℂ) (f : O) :
    (W'.testMinus *ᵥ y) f = -f.val.w * (W.testMinus *ᵥ y) (O.bar f) := by
  change (W'.test f ∘ Sum.inr) ⬝ᵥ y = _ * ((W.test (O.bar f) ∘ Sum.inr) ⬝ᵥ y)
  rw [h]
  exact smul_dotProduct _ _ _

omit [GaloisTheory] [FrickeTheory] in
private theorem test_minus (W : PureWitness O m V) (u : O.Ax → ℂ) (f : O) :
    (W.test *ᵥ (u - O.c.val *ᵥ u)) f =
      2 * (W.testMinus *ᵥ (u ∘ Sum.inr)) f := by
  rw [mulVec_sub, ← W.antiTest_eq, W.antiTest_signs, W.test_signs, Pi.sub_apply,
    Pi.add_apply, Pi.sub_apply]
  ring

private theorem calibrate
    (hJ : P.J m ∈ O.lattice)
    (hreal : ∀ f, conj (P.J m f) = (-1)^m * P.J m (O.bar f))
    (g : O) (hJ0 : P.J m g ≠ 0) (hc : P.coeff g ≠ 0)
    (h : Reindex W W') (r : ℚ) (hr : r ≠ 0) :
    ∃ x, W'.MinusGenerator x ∧ ∀ u, P.Readout W r u → W'.ExactFormula x u := by
  let d (f : O) := r / 2 * (P.coeff f / (O.bar f).val.regFactor m)
  obtain ⟨y, hy, htest⟩ := P.realize m hJ hreal W
  let M := DetectsEmbeddings.act W.testMinus d
  let x := M *ᵥ y
  have e (f : O) : (W.testMinus *ᵥ x) f = d f * P.J m f := by
    unfold x M
    rw [W.detectsMinus.act_spec, htest]
  refine ⟨x, W'.minusGenerator_of_ne ?_ ?_, ?_⟩
  · have hM := W.detectsMinus.act_rat (P.ratio_gal m r)
    intro σ hσ
    rw [show x = M *ᵥ y from rfl, twist_matrix_mulVec, hy σ hσ]
    exact congrArg (· *ᵥ y) (hM σ hσ)
  · intro hz
    have h' := e g
    rw [hz, mulVec_zero] at h'
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (Rat.cast_ne_zero.mpr hr) (by norm_num))
      (div_ne_zero hc (Newform.regFactor_ne _ _))) hJ0 h'.symm
  · intro u hu f
    rw [reindex_minus h, reindex_minus h, e, Newform.regulator_eq]
    unfold d
    rw [Orbit.bar_bar]
    have e' := hu (O.bar f)
    rw [test_minus, Orbit.L, Orbit.bar_val] at e'
    rw [← mul_div_cancel_left₀ ((W.testMinus *ᵥ _) _) (two_ne_zero' ℂ), e']
    field_simp [Newform.regFactor_ne]

end Params

/-! ### Fricke change -/

namespace Orbit

variable (O)

/-- Fricke change of tests. -/
def wFlip (x : O → ℂ) (f : O) : ℂ :=
  -f.val.w * x (O.bar f)

/-- The Fricke change preserves the lattice. We group in a conjugation
identity for use with the real structure. -/
def FrickeLattice : Prop :=
  (∀ f : O, conj f.val.w = (O.bar f).val.w) ∧
    O.wFlip '' (O.lattice : Set _) = (O.lattice : Set _)

end Orbit

namespace PureWitness

variable {m : ℕ} {V : RSys ⊥ HT O.Ax}

-- These constructions are only used for existence.
private def flipM {ι : Type} (A : Matrix O ι ℂ) : Matrix O ι ℂ :=
  .of fun f i => -f.val.w * A (O.bar f) i

omit [GaloisTheory] [FrickeTheory] in
private theorem flip_mul {ι κ : Type} [Fintype ι] (A : Matrix O ι ℂ) (B : Matrix ι κ ℂ) :
    flipM A * B = flipM (A * B) := by
  ext
  simp [Matrix.mul_apply, flipM, Finset.mul_sum, mul_assoc]

omit [GaloisTheory] [FrickeTheory] in
private theorem flip_vec {ι : Type} [Fintype ι] (A : Matrix O ι ℂ) (x : ι → ℂ) :
    flipM A *ᵥ x = O.wFlip (A *ᵥ x) := by
  funext f
  exact smul_dotProduct (-f.val.w) (A (O.bar f)) x

omit [GaloisTheory] [FrickeTheory] in
private theorem flip_smul {ι : Type} (A : Matrix O ι ℂ) (c : ℂ) :
    flipM (c • A) = c • flipM A := by
  ext
  exact mul_left_comm ..

open FrickeTheory

private theorem detects_flip {A : Matrix O O ℂ} (h : DetectsEmbeddings O A) :
    DetectsEmbeddings O (flipM A) where
  inv := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    intro x y e
    rw [flip_vec, flip_vec] at e
    refine h.inj (funext fun g => ?_)
    obtain ⟨f, rfl⟩ := O.bar.surjective g
    exact mul_left_cancel₀ (neg_ne_zero.mpr (w_ne_zero _)) (congrFun e f)
  proj σ f := by
    obtain ⟨r, hr, h⟩ := h.proj σ (O.bar f)
    refine ⟨σ f.val.w * r / (O.gal σ f).val.w,
      div_ne_zero (mul_ne_zero ((map_ne_zero σ).mpr (w_ne_zero _)) hr) (w_ne_zero _),
      fun i => ?_⟩
    simp only [flipM, of_apply, map_mul, map_neg, h, Orbit.gal_bar]
    field_simp [w_ne_zero]

private def flip (W : PureWitness O m V) (h : O.FrickeLattice) :
    PureWitness O m V where
  test := flipM W.test
  lattice := by
    simp_rw [flip_vec]
    refine Eq.trans ?_ h.2
    rw [← W.lattice, ← Set.range_comp]
    rfl
  real f := by
    rw [flip_mul]
    funext j
    have e := congrFun (W.real (O.bar f)) j
    simp only [Function.comp_apply, Pi.smul_apply, flipM, of_apply,
      smul_eq_mul] at e ⊢
    rw [map_mul, map_neg, h.1, e, mul_left_comm]
  hol t := by rw [flip_mul, W.hol, flip_smul]
  anti t := by rw [flip_mul, flip_mul, W.anti, flip_smul]
  splitPlus := detects_flip W.splitPlus
  splitMinus := detects_flip W.splitMinus
  jump_conj := W.jump_conj
  jump_plane σ f x := by
    rw [flip_mul]
    simp only [flip_vec, Orbit.wFlip, mul_eq_zero,
      neg_eq_zero, w_ne_zero, false_or]
    exact W.jump_plane σ (O.bar f) x

/-- Switch to point-model tests. -/
theorem change_tests (W : PureWitness O m V) (hW : W.MuModel) (h : O.FrickeLattice) :
    ∃ W' : PureWitness O m V, W'.PointModel ∧ Params.Reindex W W' := by
  refine ⟨W.flip h, ?_, fun _ => rfl⟩
  have e : (W.flip h).dR = flipM W.dR := by
    rw [dR, dR, flip_smul, ← flip_mul]; rfl
  intro σ u hu f j
  rw [e]
  simp only [flipM, of_apply, map_mul, map_neg, hW σ, Orbit.gal_bar]
  rw [Orbit.gal_w σ u f hu]
  ring

end PureWitness

theorem obtain_calibrated (m : ℕ) (hl : O.FrickeLattice)
    {M q : ℕ} (hM : 5 ≤ M) (hq : q.Prime) (he : M = O.level * q)
    {a : ZMod M} (ha : IsUnit a) (h1 : (a.val : ZMod O.level) = 1)
    (hJ : O.signed m a ∈ O.lattice)
    (hreal : ∀ f, conj (O.signed m a f) = (-1)^m * O.signed m a (O.bar f))
    (g : O) (hg : O.signed m a g ≠ 0) :
    ∃ P : Params O, P.Calibrated m := by
  obtain ⟨P, e, hc⟩ := Params.create m hM hq he ha h1 g
  refine ⟨P, fun V W hW => ?_⟩
  obtain ⟨W', hW', h⟩ := W.change_tests hW hl
  rw [← e] at hJ hreal hg
  exact ⟨W', hW', h, Params.calibrate hJ hreal g hg hc h⟩

end OAI.NumberTheory.Transcendence.MixedTate.Modular
