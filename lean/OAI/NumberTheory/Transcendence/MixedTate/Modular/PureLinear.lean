module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Packet
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Using the period-lattice description

Some linear algebra of the split signed pieces and coefficient action on
twisted modular homology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix
open Function (Injective Surjective)
open scoped ComplexConjugate

namespace Orbit

variable (O : Orbit)

/-- An equivariant diagonal, i.e., a scalar in the coefficient field,
represented by its list across all embeddings. -/
def Equivariant (a : O → ℂ) : Prop :=
  ∀ (σ : Gal(ℂ/ℚ)) (f : O), σ (a f) = a (O.gal σ f)

end Orbit

namespace DetectsEmbeddings

variable {O : Orbit} {s : Matrix O O ℂ} (h : DetectsEmbeddings O s)
/-- Coefficient action on one sign. -/
def act (s : Matrix O O ℂ) (a : O → ℂ) : Matrix O O ℂ :=
  s⁻¹ * (diagonal a * s)

include h

lemma inj : Injective s.mulVec :=
  mulVec_injective_of_isUnit ((s.isUnit_iff_isUnit_det).2 h.inv.isUnit)

lemma act_spec (a x : O → ℂ) (f : O) :
    (s *ᵥ (act s a *ᵥ x)) f = a f * (s *ᵥ x) f := by
  rw [act, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ h.inv.isUnit, Matrix.one_mul,
    ← mulVec_mulVec, mulVec_diagonal]

lemma twist_test (σ : Gal(ℂ/ℚ)) (f : O) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ x : O → ℂ,
      σ ((s *ᵥ x) f) = r * (s *ᵥ twist σ.toRingEquiv x) (O.gal σ f) := by
  obtain ⟨r, rn, e⟩ := h.proj σ f
  refine ⟨r, rn, fun x => ?_⟩
  simp only [mulVec, dotProduct, map_sum, map_mul, e, mul_assoc, Finset.mul_sum]
  rfl

lemma act_rat {a : O → ℂ} (ha : O.Equivariant a) : IsRationalPoint ℚ (act s a) := by
  intro σ hσ
  let σ' : Gal(ℂ/ℚ) := { σ with commutes' := hσ }
  refine Matrix.mulVec_injective (funext fun y => h.inj (funext fun i => ?_))
  obtain ⟨x, rfl⟩ := twist_surjective σ'.toRingEquiv y
  obtain ⟨f, rfl⟩ := (O.gal σ').surjective i
  obtain ⟨r, rn, hr⟩ := h.twist_test σ' f
  change (s *ᵥ (twist σ'.toRingEquiv (act s a) *ᵥ _)) _ = _
  apply mul_left_cancel₀ rn
  rw [← twist_matrix_mulVec, ← hr, h.act_spec, h.act_spec, map_mul, ha, hr, mul_left_comm]

/-- Any nonzero rational vector is a generator. -/
lemma test_ne_zero [GaloisTheory] {x : O → ℂ} (hx : IsRationalPoint ℚ x) (hx0 : x ≠ 0) (f : O) :
    (s *ᵥ x) f ≠ 0 := by
  intro e
  refine hx0 (h.inj ?_)
  rw [mulVec_zero]
  ext g
  obtain ⟨σ, rfl⟩ := O.transitive f g
  obtain ⟨r, rn, hr⟩ := h.twist_test σ f
  specialize hr x
  rw [hx _ (.rat _), e, map_zero] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left rn

lemma test_ratio {x y : O → ℂ} (hx : IsRationalPoint ℚ x) (hy : IsRationalPoint ℚ y) :
    O.Equivariant ((s *ᵥ x) / (s *ᵥ y)) := by
  intro σ f
  obtain ⟨r, rn, hr⟩ := h.twist_test σ f
  rw [Pi.div_apply, Pi.div_apply, map_div₀, hr, hr, hx _ (.rat _), hy _ (.rat _),
    mul_div_mul_left _ _ rn]

end DetectsEmbeddings

variable {O : Orbit} {m : ℕ} {V : RSys ⊥ HT O.Ax}

namespace PureWitness

variable (W : PureWitness O m V)

def testPlus : Matrix O O ℂ := W.test.submatrix id Sum.inl

def antiTest : Matrix O O.Ax ℂ := W.test * O.c.val

lemma test_signs (x : O.Ax → ℂ) :
    W.test *ᵥ x =
      (W.testPlus *ᵥ (x ∘ Sum.inl)) + (W.testMinus *ᵥ (x ∘ Sum.inr)) := by
  ext
  exact Fintype.sum_sum_type _

lemma antiTest_signs (x : O.Ax → ℂ) :
    W.antiTest *ᵥ x =
      (W.testPlus *ᵥ (x ∘ Sum.inl)) - (W.testMinus *ᵥ (x ∘ Sum.inr)) := by
  rw [antiTest, ← mulVec_mulVec, W.test_signs, O.c_mulVec, sub_eq_add_neg, ← mulVec_neg]
  rfl

lemma antiTest_eq (x : O.Ax → ℂ) :
    W.antiTest *ᵥ x = W.test *ᵥ (O.c.val *ᵥ x) := (mulVec_mulVec ..).symm

lemma detect {x y : O.Ax → ℂ}
    (e : W.test *ᵥ x = W.test *ᵥ y) (e' : W.antiTest *ᵥ x = W.antiTest *ᵥ y) : x = y := by
  rw [W.test_signs, W.test_signs] at e
  rw [W.antiTest_signs, W.antiTest_signs] at e'
  have h : W.testPlus *ᵥ (x ∘ Sum.inl) = W.testPlus *ᵥ (y ∘ Sum.inl) := by
    ext f
    have h := congrFun e f
    have h' := congrFun e' f
    simp only [Pi.add_apply, Pi.sub_apply] at h h'
    linear_combination h / 2 + h' / 2
  rw [h] at e
  funext i
  cases i with
  | inl i => exact congrFun (W.splitPlus.inj h) i
  | inr i => exact congrFun (W.splitMinus.inj (add_left_cancel e)) i

lemma test_surjective : Surjective W.test.mulVec := by
  intro y
  refine ⟨Sum.elim (W.testPlus⁻¹ *ᵥ y) 0, ?_⟩
  rw [W.test_signs]
  change (W.testPlus *ᵥ (W.testPlus⁻¹ *ᵥ y)) + (W.testMinus *ᵥ 0) = _
  rw [mulVec_mulVec, mul_nonsing_inv W.testPlus W.splitPlus.inv.isUnit, one_mulVec,
    mulVec_zero, add_zero]

lemma conj_test (x : O.Ax → ℂ) (f : O) :
    conj ((W.test *ᵥ x) f) =
      (-1) ^ (m+1) * (W.antiTest *ᵥ twist conjGal x) (O.bar f) := by
  simp only [mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  exact congrArg (· * conj (x j)) (congrFun (W.real f) j)

lemma detect_real {x y : O.Ax → ℂ}
    (hx : twist conjGal x = x) (hy : twist conjGal y = y)
    (e : W.test *ᵥ x = W.test *ᵥ y) : x = y := by
  refine W.detect e (funext fun i => ?_)
  obtain ⟨f, rfl⟩ := O.bar.surjective i
  have h := congrArg (fun z => conj (z f)) e
  rw [W.conj_test, W.conj_test, hx, hy] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

lemma detect_rat {x y : O.Ax → ℂ}
    (hx : IsRationalPoint ℚ x) (hy : IsRationalPoint ℚ y)
    (e : W.test *ᵥ x = W.test *ᵥ y) : x = y :=
  W.detect_real (hx _ (.rat _)) (hy _ (.rat _)) e

/-- Real period-lattice map is an isomorphism. -/
def realPeriods : (O.Ax → ℝ) ≃ₗ[ℝ] (O → ℂ) :=
  LinearEquiv.ofInjectiveOfFinrankEq (W.test.mulVecLin.restrictScalars ℝ ∘ₗ
    LinearMap.compLeft Complex.ofRealLI.toLinearMap _) (by
      intro x y e
      have eq : (fun i => (x i : ℂ)) = (fun i => (y i : ℂ)) :=
        W.detect_real (funext fun i => Complex.conj_ofReal _) (funext fun i => Complex.conj_ofReal _) e
      exact funext fun i => Complex.ofReal_injective (congrFun eq i))
    (by rw [Module.finrank_pi, Module.finrank_pi_fintype]
        simp [Orbit.Ax, mul_two])

lemma realPeriods_apply (v : O.Ax → ℝ) :
    W.realPeriods v = W.test *ᵥ (fun i => (v i : ℂ)) := rfl

lemma lattice_iff {y : O → ℂ} :
    y ∈ O.lattice ↔ ∃ x : O.Ax → ℂ, IsRationalPoint ℚ x ∧ W.test *ᵥ x = y := by
  change y ∈ (O.lattice : Set (O → ℂ)) ↔ _
  rw [← W.lattice]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, ?_, rfl⟩
    exact fun σ _ => funext fun i => map_ratCast σ _
  · rintro ⟨x, hx, rfl⟩
    choose v hv using fun i => isRationalPoint_iff.mp (isRationalPoint_pi_iff.mp hx i)
    refine ⟨v, congrArg W.test.mulVec (funext fun i => ?_)⟩
    simpa using hv i

lemma test_mem {x : O.Ax → ℂ} (hx : IsRationalPoint ℚ x) : W.test *ᵥ x ∈ O.lattice :=
  W.lattice_iff.mpr ⟨x, hx, rfl⟩

lemma test_T (t : HT) (x : O.Ax → ℂ) :
    W.test *ᵥ ((V.T t).val *ᵥ x) = hodgeChar (holType m) t • (W.test *ᵥ x) := by
  rw [mulVec_mulVec, W.hol, smul_mulVec]

lemma antiTest_T (t : HT) (x : O.Ax → ℂ) :
    W.antiTest *ᵥ ((V.T t).val *ᵥ x) =
      hodgeChar (holType m).swap t • (W.antiTest *ᵥ x) := by
  rw [antiTest, mulVec_mulVec, W.anti, smul_mulVec]

include W in
lemma pureWeight : V.PureWeight id (wt m) := by
  rw [RSys.pureWeight_iff_mulVec]
  intro t x
  apply W.detect
  · rw [W.test_T, mulVec_smul, hodgeChar_apply]
    dsimp only [id]
    rw [← zpow_add₀ (Units.ne_zero t)]
    congr 2
    simp only [holType, wt]
    omega
  · rw [W.antiTest_T, mulVec_smul, hodgeChar_apply]
    dsimp only [id]
    rw [← zpow_add₀ (Units.ne_zero t)]
    congr 2
    simp only [holType, wt, Prod.fst_swap, Prod.snd_swap]
    omega

def distinguish : HT := (Units.mk0 (2 : ℂ) (by norm_num), 1)

lemma distinguish_ne {i j : ℤ × ℤ} (h : i.1 ≠ j.1) :
    hodgeChar i distinguish ≠ hodgeChar j distinguish := by
  intro e
  apply h
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 from one_lt_two)).injective
  have ec : (2 : ℂ) ^ i.1 = (2 : ℂ) ^ j.1 := by
    simpa [hodgeChar_apply, distinguish] using e
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_zpow, Complex.ofReal_ofNat]
  exact ec

lemma hol_ne :
    hodgeChar (holType m) distinguish ≠ hodgeChar (holType m).swap distinguish :=
  distinguish_ne (by simp [holType])

include W in
lemma negative : V.F id 0 = ⊥ := by
  rw [RSys.F]
  refine bot_unique (iSup₂_le fun i hi x hx => ?_)
  change x = 0
  have h : (V.T distinguish).val *ᵥ x = hodgeChar i distinguish • x :=
    RSys.mem_hodgePiece.mp hx _
  apply W.detect
  · have e := W.test_T distinguish x
    rw [h, mulVec_smul] at e
    rw [mulVec_zero]
    by_contra hn
    exact distinguish_ne (by simp [holType]; omega) (smul_left_injective ℂ hn e)
  · have e := W.antiTest_T distinguish x
    rw [h, mulVec_smul] at e
    rw [mulVec_zero]
    by_contra hn
    exact distinguish_ne (by simp [holType]; omega) (smul_left_injective ℂ hn e)

lemma minus_zero_iff {x : O.Ax → ℂ} :
    x ∘ Sum.inr = 0 ↔ W.test *ᵥ x = W.antiTest *ᵥ x := by
  rw [W.test_signs, W.antiTest_signs, sub_eq_add_neg, add_right_inj,
    eq_comm (a := _ *ᵥ _), neg_eq_self]
  exact ⟨fun h => by rw [h, mulVec_zero], fun h => W.splitMinus.inj (h.trans (mulVec_zero _).symm)⟩

include W in
lemma detect_minus {x : O.Ax → ℂ} (hx : x ∘ Sum.inr = 0)
    (hy : ((V.T distinguish).val *ᵥ x) ∘ Sum.inr = 0) : x = 0 := by
  rw [W.minus_zero_iff] at hx hy
  rw [W.test_T, W.antiTest_T, hx] at hy
  have h : W.antiTest *ᵥ x = 0 :=
    by_contra fun hn => hol_ne (smul_left_injective ℂ hn hy)
  apply W.detect
  · rw [mulVec_zero, hx, h]
  · rw [mulVec_zero, h]

/-- Componentwise coefficient action by a scalar list. -/
def coeff (a : O → ℂ) : Matrix O.Ax O.Ax ℂ :=
  fromBlocks (DetectsEmbeddings.act W.testPlus a) 0 0
    (DetectsEmbeddings.act W.testMinus a)

lemma coeff_apply (a : O → ℂ) (x : O.Ax → ℂ) :
    W.coeff a *ᵥ x =
    Sum.elim (DetectsEmbeddings.act W.testPlus a *ᵥ (x ∘ Sum.inl))
      (DetectsEmbeddings.act W.testMinus a *ᵥ (x ∘ Sum.inr)) := by
  have e : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) :=
    funext fun i => by cases i <;> rfl
  nth_rw 1 [e]
  exact fromBlocks_mulVec_sumElim_diag ..

lemma coeff_signs (a : O → ℂ) (x : O.Ax → ℂ) :
    (W.coeff a *ᵥ x) ∘ Sum.inl = DetectsEmbeddings.act W.testPlus a *ᵥ (x ∘ Sum.inl) ∧
    (W.coeff a *ᵥ x) ∘ Sum.inr = DetectsEmbeddings.act W.testMinus a *ᵥ (x ∘ Sum.inr) := by
  rw [W.coeff_apply]
  exact ⟨rfl, rfl⟩

lemma detectsPlus : DetectsEmbeddings O W.testPlus := W.splitPlus
lemma detectsMinus : DetectsEmbeddings O W.testMinus := W.splitMinus

lemma test_coeff (a : O → ℂ) (x : O.Ax → ℂ) :
    W.test *ᵥ (W.coeff a *ᵥ x) = a * (W.test *ᵥ x) := by
  funext f
  rw [W.test_signs, W.test_signs, (W.coeff_signs ..).1, (W.coeff_signs ..).2, Pi.add_apply,
    W.detectsPlus.act_spec, W.detectsMinus.act_spec, Pi.mul_apply, Pi.add_apply, mul_add]

lemma antiTest_coeff (a : O → ℂ) (x : O.Ax → ℂ) :
    W.antiTest *ᵥ (W.coeff a *ᵥ x) = a * (W.antiTest *ᵥ x) := by
  funext f
  rw [W.antiTest_signs, W.antiTest_signs, (W.coeff_signs ..).1, (W.coeff_signs ..).2, Pi.sub_apply,
    W.detectsPlus.act_spec, W.detectsMinus.act_spec, Pi.mul_apply, Pi.sub_apply, mul_sub]

lemma coeff_one : W.coeff 1 = 1 := by
  refine Matrix.mulVec_injective (funext fun x => W.detect ?_ ?_)
  · rw [W.test_coeff, one_mulVec, one_mul]
  · rw [W.antiTest_coeff, one_mulVec, one_mul]

lemma coeff_mul (a b : O → ℂ) :
    W.coeff (a * b) = W.coeff a * W.coeff b := by
  refine Matrix.mulVec_injective (funext fun x => W.detect ?_ ?_)
  · rw [← mulVec_mulVec, W.test_coeff, W.test_coeff, W.test_coeff, mul_assoc]
  · rw [← mulVec_mulVec, W.antiTest_coeff, W.antiTest_coeff, W.antiTest_coeff, mul_assoc]

def coeffGL (a : O → ℂ) (ha : ∀ f, a f ≠ 0) : GL O.Ax ℂ where
  val := W.coeff a
  inv := W.coeff a⁻¹
  val_inv := by rw [← W.coeff_mul, show a * a⁻¹ = 1 from funext fun f => mul_inv_cancel₀ (ha f),
    W.coeff_one]
  inv_val := by rw [← W.coeff_mul, show a⁻¹ * a = 1 from funext fun f => inv_mul_cancel₀ (ha f),
    W.coeff_one]

lemma coeff_T (a : O → ℂ) (t : HT) :
    W.coeff a * (V.T t).val = (V.T t).val * W.coeff a := by
  refine Matrix.mulVec_injective (funext fun x => W.detect ?_ ?_) <;>
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [W.test_coeff, W.test_T, W.test_T, W.test_coeff, mul_smul_comm]
  · rw [W.antiTest_coeff, W.antiTest_T, W.antiTest_T, W.antiTest_coeff, mul_smul_comm]

lemma coeff_jump (a : O → ℂ) (σ : GalC) :
    W.coeff a * (V.jump σ).val = (V.jump σ).val * W.coeff a := by
  refine Matrix.mulVec_injective (funext fun x => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have h (f : O) :
      (W.test *ᵥ ((V.jump σ).val *ᵥ (W.coeff a *ᵥ x))) f =
        a f * (W.test *ᵥ ((V.jump σ).val *ᵥ x)) f ∧
      (W.antiTest *ᵥ ((V.jump σ).val *ᵥ (W.coeff a *ᵥ x))) f =
        a f * (W.antiTest *ᵥ ((V.jump σ).val *ᵥ x)) f := by
    have H := W.jump_plane σ f ((W.coeff a *ᵥ x) - a f • x)
    rw [← antiTest] at H
    simpa only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_eq_zero, W.test_coeff, W.antiTest_coeff, Pi.mul_apply, forall_const] using H
  apply W.detect
  · rw [W.test_coeff]
    exact funext fun f => (h f).1.symm
  · rw [W.antiTest_coeff]
    exact funext fun f => (h f).2.symm

lemma coeff_rat {a : O → ℂ} (ha : O.Equivariant a) : IsRationalPoint ℚ (W.coeff a) := by
  rw [isRationalPoint_matrix_iff]
  rintro (i|i) (j|j)
  · exact isRationalPoint_matrix_iff.mp (W.detectsPlus.act_rat ha) i j
  · exact isRationalPoint_zero
  · exact isRationalPoint_zero
  · exact isRationalPoint_matrix_iff.mp (W.detectsMinus.act_rat ha) i j

include W in
lemma lattice_mul {a y : O → ℂ} (ha : O.Equivariant a) (hy : y ∈ O.lattice) :
    a * y ∈ O.lattice := by
  obtain ⟨x, hx, rfl⟩ := W.lattice_iff.mp hy
  rw [← W.test_coeff]
  apply W.test_mem
  intro σ hσ
  rw [twist_matrix_mulVec, W.coeff_rat ha σ hσ, hx σ hσ]

lemma minusGenerator_of_ne [GaloisTheory] {x : O → ℂ}
    (hx : IsRationalPoint ℚ x) (hx0 : x ≠ 0) : W.MinusGenerator x :=
  ⟨hx, W.detectsMinus.test_ne_zero hx hx0⟩

lemma minusGenerator_one [GaloisTheory] : W.MinusGenerator 1 :=
  W.minusGenerator_of_ne isRationalPoint_one one_ne_zero

end PureWitness

namespace Orbit

/-- The period lattice is a rational form. -/
def IsQForm (O : Orbit) : Prop :=
  ∃ e : (O.Ax → ℝ) ≃ₗ[ℝ] (O → ℂ),
    (O.lattice : Set (O → ℂ)) =
      Set.range (fun x : O.Ax → ℚ => e (fun i => (x i : ℝ)))

/-- Equivariant scalars preserve the period lattice. -/
def DiagOK (O : Orbit) : Prop :=
  ∀ (a : O → ℂ), O.Equivariant a → ∀ (y : O → ℂ), y ∈ O.lattice → a * y ∈ O.lattice

end Orbit

lemma PureWitness.isQForm (W : PureWitness O m V) : O.IsQForm := by
  refine ⟨W.realPeriods, ?_⟩
  simp_rw [W.realPeriods_apply, Complex.ofReal_ratCast]
  exact W.lattice.symm

lemma PureWitness.diagOK (W : PureWitness O m V) : O.DiagOK :=
  fun _ ha _ hy => W.lattice_mul ha hy

/-- Assembly input for modular simplicity: a Galois-equivariant matrix
on the period-lattice side must be diagonal. -/
class NoMix : Prop where
  diag {O O' : Orbit} (q : O.IsQForm) (d : O.DiagOK) (q' : O'.IsQForm) (d' : O'.DiagOK)
    (A : Matrix O O' ℂ)
    (gal : ∀ (σ : Gal(ℂ/ℚ)) f g, σ (A f g) = A (O.gal σ f) (O'.gal σ g))
    (pres : ∀ x, x ∈ O'.lattice → A *ᵥ x ∈ O.lattice)
    (f : O) (g : O') : f.val ≠ g.val → A f g = 0

end OAI.NumberTheory.Transcendence.MixedTate.Modular
