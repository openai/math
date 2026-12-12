module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PureLinear
public import OAI.NumberTheory.Transcendence.Groups.MatrixField
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Exact and broad normalizations

The exact ML normalization of the minus part implies the packet condition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix

namespace Newform

variable (f : Newform)

/-- Nonzero algebraic factor in the regulator. -/
def regFactor (m : ℕ) : ℂ :=
  f.w * m.factorial * (m+1).factorial * (f.level : ℂ) ^ (m+1)

lemma regFactor_alg [FrickeTheory] (m : ℕ) : f.regFactor m ∈ qbar :=
  mul_mem (mul_mem (mul_mem (FrickeTheory.w_alg f) (natCast_mem ..)) (natCast_mem ..))
    (pow_mem (natCast_mem ..) _)

lemma regFactor_ne [FrickeTheory] (m : ℕ) : f.regFactor m ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (FrickeTheory.w_ne_zero f)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr f.positive.ne'))

lemma regulator_eq (m : ℕ) :
    f.regulator m = f.regFactor m * tau ^ wt m * f.bar.L (m+2) := rfl

end Newform

lemma Orbit.gal_fix [GaloisTheory] (O : Orbit) {σ : Gal(ℂ/ℚ)}
    (hσ : Fixes σ.toRingEquiv qbar) (f : O) :
    O.gal σ f = f := by
  refine Orbit.Member.ext ?_
  rw [O.gal_val]
  refine GaloisTheory.a_injective (funext fun n => ?_)
  rw [GaloisTheory.gal_a]
  exact hσ ⟨_, GaloisTheory.algebraic _ _⟩

namespace PureWitness

variable {O : Orbit} {m : ℕ} {V : RSys ⊥ HT O.Ax}
variable (W : PureWitness O m V)

/-- Matrix giving the scaled L-values from minus coordinates. -/
def regMat (x : O → ℂ) : Matrix O O ℂ :=
  (diagonal (fun f : O =>
      (f.val.regFactor m * (W.testMinus *ᵥ x) f)⁻¹) * W.testMinus).submatrix O.bar id

variable {W} {x : O → ℂ}

lemma regMat_mulVec (W : PureWitness O m V) (x y : O → ℂ) (f : O) :
    (W.regMat x *ᵥ y) f =
      ((O.bar f).val.regFactor m * (W.testMinus *ᵥ x) (O.bar f))⁻¹ *
        (W.testMinus *ᵥ y) (O.bar f) := by
  simp only [regMat]
  change ((_ * W.testMinus) *ᵥ y) (O.bar f) = _
  rw [← mulVec_mulVec, mulVec_diagonal]

lemma regMat_unit [FrickeTheory] (hx : W.MinusGenerator x) : IsUnit (W.regMat x) := by
  refine mulVec_injective_iff_isUnit.mp (fun u v e => W.detectsMinus.inj (funext fun f => ?_))
  obtain ⟨g, rfl⟩ := O.bar.surjective f
  have h := congrFun e g
  rw [regMat_mulVec, regMat_mulVec] at h
  exact mul_left_cancel₀ (inv_ne_zero (mul_ne_zero (Newform.regFactor_ne _ _) (hx.2 _))) h

lemma regMat_rat [GaloisTheory] [FrickeTheory] (hx : IsRationalPoint ℚ x) :
    IsRationalPoint qbar (W.regMat x) := by
  intro σ hσ
  let σ' : Gal(ℂ/ℚ) := { σ with commutes' := Fixes.rat σ }
  change twist σ'.toRingEquiv _ = _
  refine Matrix.mulVec_injective (funext fun z => ?_)
  obtain ⟨y, rfl⟩ := twist_surjective σ'.toRingEquiv z
  rw [← twist_matrix_mulVec]
  funext f
  change σ' ((W.regMat x *ᵥ y) f) = _
  rw [regMat_mulVec, regMat_mulVec]
  generalize O.bar f = g
  obtain ⟨r, rn, hr⟩ := W.detectsMinus.twist_test σ' g
  rw [O.gal_fix hσ g] at hr
  have fix : σ' (g.val.regFactor m) = g.val.regFactor m := hσ ⟨_, g.val.regFactor_alg m⟩
  rw [map_mul, map_inv₀, map_mul, fix, hr, hr, hx _ (.rat _)]
  rw [mul_left_comm (g.val.regFactor m) r, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ rn]

lemma ExactFormula.broad [GaloisTheory] [FrickeTheory] {u : O.Ax → ℂ}
    (e : W.ExactFormula x u) (hx : W.MinusGenerator x) :
    ∃ A : GL O ℂ, IsRationalPoint qbar A ∧
      A.val *ᵥ (u ∘ Sum.inr) = (tau ^ wt m) • (O.L m) := by
  refine ⟨(regMat_unit hx).unit, isRationalPoint_gl_iff.mpr (regMat_rat hx.1), ?_⟩
  change W.regMat x *ᵥ _ = _
  funext f
  rw [regMat_mulVec, e, Newform.regulator_eq, inv_mul_eq_iff_eq_mul₀
    (mul_ne_zero (Newform.regFactor_ne _ _) (hx.2 _))]
  change _ = _ * (tau ^ wt m * f.val.L (m+2))
  rw [Orbit.bar_val, Newform.bar_bar]
  ring

/-- Transfer the exact formula to a new generator. -/
lemma ExactFormula.transfer {u : O.Ax → ℂ}
    (e : W.ExactFormula x u) (hx : W.MinusGenerator x)
    {y : O → ℂ} (hy : W.MinusGenerator y) :
    ∃ a : O → ℂ, O.Equivariant a ∧ (∀ f, a f ≠ 0) ∧
      W.ExactFormula y (W.coeff a *ᵥ u) := by
  refine ⟨_, W.detectsMinus.test_ratio hy.1 hx.1,
    fun f => div_ne_zero (hy.2 f) (hx.2 f), fun f => ?_⟩
  rw [(W.coeff_signs ..).2, W.detectsMinus.act_spec, Pi.div_apply, e,
    mul_left_comm, div_mul_cancel₀ _ (hx.2 _)]

end PureWitness

namespace Packet

variable {O : Orbit} {m : ℕ} (p : Packet O m)
variable {F : IntermediateField qbar ℂ}

private lemma mulVec_mem {A : GL O ℂ} (h : IsRationalPoint qbar A)
    {x : O → ℂ} (hx : ∀ f, x f ∈ F) (f : O) :
    (A.val *ᵥ x) f ∈ F := by
  refine sum_mem fun g _ => mul_mem ?_ (hx g)
  obtain ⟨z, hz⟩ := isRationalPoint_iff.mp
    (isRationalPoint_matrix_iff.mp (isRationalPoint_gl_iff.mp h) f g)
  change A.val f g ∈ F
  rw [← hz]
  exact F.algebraMap_mem _

lemma minus_mem_iff (ht : tau ∈ F) :
    (∀ f, p.minus f ∈ F) ↔ (∀ f, O.L m f ∈ F) := by
  obtain ⟨A, hA, e⟩ := p.regulator
  have h : tau ^ wt m ∈ F := zpow_mem ht _
  constructor
  · intro hx f
    have hb := mulVec_mem hA (x := p.u ∘ Sum.inr) hx f
    rw [e, Pi.smul_apply, smul_eq_mul] at hb
    rw [← inv_mul_cancel_left₀ (zpow_ne_zero (wt m) tau_ne_zero) (O.L m f)]
    exact mul_mem (F.inv_mem h) hb
  · intro hx f
    change (p.u ∘ Sum.inr) f ∈ F
    rw [← one_mulVec (p.u ∘ Sum.inr), ← A.inv_mul, ← mulVec_mulVec, e]
    exact mulVec_mem hA.inv (fun g => mul_mem h (hx g)) _

lemma matrixField_le_iff (ht : tau ∈ F) :
    matrixField qbar p.E.P ≤ F ↔
      matrixField qbar p.V.P ≤ F ∧ (∀ f, p.plus f ∈ F) ∧ (∀ f, O.L m f ∈ F) := by
  rw [← p.minus_mem_iff ht, ← matrixField_inv, E_P_inv, Groups.matrixField_le_iff,
    ← matrixField_inv, Groups.matrixField_le_iff]
  constructor
  · exact fun h =>
      ⟨fun i j => h (.inl i) (.inl j),
        fun f => h (.inl (.inl f)) (.inr ()),
        fun f => h (.inl (.inr f)) (.inr ())⟩
  · rintro ⟨hv, hp, hm⟩ (i|_) (j|_)
    · exact hv i j
    · cases i with
      | inl f => exact hp f
      | inr f => exact hm f
    · exact zero_mem _
    · exact one_mem _

end Packet

namespace Choice

variable (c : Choice)

lemma coords_mem_iff {F : IntermediateField qbar ℂ} (ht : tau ∈ F)
    (hv : ∀ i, matrixField qbar (c.pkt i).V.P ≤ F) :
    (∀ j, c.coords j ∈ F) ↔ (∀ i, matrixField qbar (c.pkt i).E.P ≤ F) := by
  simp_rw [Packet.matrixField_le_iff _ ht]
  exact ⟨fun h i => ⟨hv i, fun f => h (.inl ⟨i, f⟩), fun f => h (.inr ⟨i, f⟩)⟩, by
    rintro h (j|j)
    exact (h _).2.1 _
    exact (h _).2.2 _⟩

end Choice
end OAI.NumberTheory.Transcendence.MixedTate.Modular
