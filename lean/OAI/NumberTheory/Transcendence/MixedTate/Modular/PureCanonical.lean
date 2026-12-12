module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PureHom
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Parameters
import OAI.NumberTheory.Transcendence.Groups.RSys.HomGroup
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Normalization

/-!
# Uniqueness in the period-lattice description

Two witnesses for the same orbit and point-model convention are canonically
comparable. The map on the lattices is compatible with Hodge structures, c,
and (using rationality of components modulo MT) jumps over ℚ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix

variable {O : Orbit} {m : ℕ}
variable {V V' : RSys ⊥ HT O.Ax}

/-- Component rationality for jumps. -/
def ConstCosets {n : Type} [DecidableEq n] [Fintype n] (X : RSys ⊥ HT n) : Prop :=
  ∀ σ κ : GalC, (X.jump σ)⁻¹ * twist κ (X.jump σ) ∈ X.mt id

namespace PureWitness

variable (W : PureWitness O m V) (W' : PureWitness O m V')

private theorem align :
    ∃ F, IsRationalPoint ℚ F ∧ W'.test * F = W.test := by
  have h (j : O.Ax) :=
    W.test_mem (x := Pi.single j 1) (by
      rw [isRationalPoint_pi_iff]
      intro i
      by_cases e : i = j <;> simp [e])
  choose a r ha using fun j => W'.lattice_iff.mp (h j)
  refine ⟨.of (fun i j => a j i), isRationalPoint_matrix_iff.mpr ?_, ?_⟩
  · exact fun i j => isRationalPoint_pi_iff.mp (r j) i
  · ext f j
    change (W'.test *ᵥ a j) f = _
    simpa using congrFun (ha j) f

private theorem align_inv {F G} (hf : IsRationalPoint ℚ F) (hg : IsRationalPoint ℚ G)
    (he : W'.test * F = W.test) (he' : W.test * G = W'.test) : F * G = 1 := by
  apply hom_ext (W' := W') (hf.mul hg) isRationalPoint_one
  rw [Matrix.mul_one, ← Matrix.mul_assoc, he, he']

theorem alignGL :
    ∃ F : GL O.Ax ℂ, IsRationalPoint ℚ F.val ∧ W'.test * F.val = W.test := by
  obtain ⟨f,hf,he⟩ := W.align W'
  obtain ⟨g,hg,he'⟩ := W'.align W
  exact ⟨⟨f,g,W.align_inv W' hf hg he he', W'.align_inv W hg hf he' he⟩,hf,he⟩

/-- Canonical isomorphism sending periods to the same periods. -/
def iso : GL O.Ax ℂ := (W.alignGL W').choose

theorem rat_iso : IsRationalPoint ℚ (W.iso W').val :=
  (W.alignGL W').choose_spec.1

theorem test_iso : W'.test * (W.iso W').val = W.test :=
  (W.alignGL W').choose_spec.2

theorem test_iso_vec (x) :
    W'.test *ᵥ ((W.iso W').val *ᵥ x) = W.test *ᵥ x := by rw [mulVec_mulVec, test_iso]

theorem anti_iso_vec (x) :
    W'.antiTest *ᵥ ((W.iso W').val *ᵥ x) = W.antiTest *ᵥ x := by
  obtain ⟨x,rfl⟩ := twist_surjective conjGal x
  ext f
  obtain ⟨f,rfl⟩ := O.bar.surjective f
  apply mul_left_cancel₀ (pow_ne_zero (m+1) (neg_ne_zero.mpr one_ne_zero))
  rw [← W.conj_test]
  have h := W'.conj_test ((W.iso W').val *ᵥ x) f
  rw [W.test_iso_vec, twist_matrix_mulVec, W.rat_iso W' _ (.rat _)] at h
  exact h.symm

theorem iso_hodge (t) :
    (W.iso W').val * (V.T t).val = (V'.T t).val * (W.iso W').val := by
  refine Matrix.mulVec_injective (funext fun x => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  apply W'.detect
  · rw [W.test_iso_vec, W.test_T, W'.test_T, W.test_iso_vec]
  · rw [W.anti_iso_vec, W.antiTest_T, W'.antiTest_T, W.anti_iso_vec]

def conjugate (σ : GalC) : GL O.Ax ℂ :=
  V'.jump σ * (W.iso W') * (V.jump σ)⁻¹

theorem conjugate_rat (h : ConstCosets (V.sum V')) (σ : GalC) :
    IsRationalPoint ℚ (W.conjugate W' σ).val := by
  have hom : (V.restrict ⊤ id).IsHom (V'.restrict ⊤ id) (W.iso W').val :=
    (RSys.isHom_top_iff ..).mpr ⟨W.rat_iso W', W.iso_hodge W'⟩
  rw [← isRationalPoint_gl_iff]
  intro κ hκ
  have r : twist κ (W.iso W') = W.iso W' := Units.ext (W.rat_iso W' _ hκ)
  suffices c : W.iso W' * ((V.jump σ)⁻¹ * twist κ (V.jump σ)) =
      ((V'.jump σ)⁻¹ * twist κ (V'.jump σ)) * W.iso W' by
    rw [conjugate, twist_mul, twist_mul, twist_inv, r]
    apply mul_left_cancel (a := (V'.jump σ)⁻¹)
    rw [← mul_assoc, ← mul_assoc, ← c]
    group
  apply Units.ext
  apply hom.joint_comm
  have e := h σ κ
  rw [RSys.sum_jump, twist_glSum, ← map_inv, ← map_mul] at e
  exact (RSys.mem_joint ..).mpr e

theorem dR_iso :
    W'.dR * V.dR V' (W.iso W').val = W.dR := by
  rw [← Matrix.one_mul W.dR]
  exact (holMatrix_dR (by rw [Matrix.one_mul, W.test_iso])).symm

theorem dR_conjugate (σ : GalC) :
    V.dR V' (W.conjugate W' σ).val = twist σ (V.dR V' (W.iso W').val) := by
  have r : twist σ (W.iso W') = W.iso W' := Units.ext (W.rat_iso W' _ (.rat _))
  suffices V'.P * W.conjugate W' σ * V.P⁻¹ =
      twist σ (V'.P * W.iso W' * V.P⁻¹) from congrArg Units.val this
  rw [conjugate, RSys.jump, RSys.jump, twist_mul, twist_mul, twist_inv, r]
  group

theorem dR_detect {F G} (r : IsRationalPoint ℚ F) (s : IsRationalPoint ℚ G)
    (h : W'.dR * V.dR V' F = W'.dR * V.dR V' G) : F = G := by
  apply hom_ext (W' := W') r s
  replace h := congrArg (· * V.P.val) h
  simp only [dR, RSys.dR, Matrix.smul_mul, Matrix.mul_assoc,
    Units.inv_mul, Matrix.mul_one] at h
  simp only [← Matrix.mul_assoc (V'.P⁻¹).val, Units.inv_mul, Matrix.one_mul] at h
  exact smul_right_injective _ (pow_ne_zero _ tau_ne_zero) h

/-- Synchronized Galois transformation of the dR tests. -/
def Synchronize : Prop :=
  ∀ σ : GalC, ∃ A : Matrix O O ℂ,
    twist σ W.dR = A * W.dR ∧ twist σ W'.dR = A * W'.dR

theorem conjugate_eq (h : ConstCosets (V.sum V')) (s : W.Synchronize W') (σ) :
    W.conjugate W' σ = W.iso W' := by
  apply Units.ext
  apply W'.dR_detect (W.conjugate_rat W' h σ) (W.rat_iso W')
  rw [W.dR_conjugate, W.dR_iso]
  obtain ⟨A, a, a'⟩ := s σ⁻¹
  apply twist_injective (σ⁻¹)
  rw [twist_matrix_mul, a, a', Matrix.mul_assoc]
  rw [show σ⁻¹ = σ.symm from rfl, twist_symm_twist, W.dR_iso]

theorem iso_hom (h : ConstCosets (V.sum V')) (s : W.Synchronize W') :
    V.IsHom V' (W.iso W').val where
  rat := W.rat_iso W'
  comm := W.iso_hodge W'
  rat_dR := fun σ _ => by rw [← W.dR_conjugate, W.conjugate_eq W' h s]

variable {W W'}

theorem PointModel.sync (w : W.PointModel) (w' : W'.PointModel) :
    W.Synchronize W' := by
  intro σ
  obtain ⟨v, hv⟩ := exists_cyclo σ O.level
  let u : ℕ := v.val.val
  let κ : Gal(ℂ/ℚ) := { σ with commutes' := Fixes.rat σ }
  refine ⟨.of fun i j => if O.gal κ i = j then (j.val.eps u)⁻¹ else 0,
    Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · exact (w κ u hv i j).trans (by simp [Matrix.mul_apply])
  · exact (w' κ u hv i j).trans (by simp [Matrix.mul_apply])

theorem MuModel.sync (w : W.MuModel) (w' : W'.MuModel) :
    W.Synchronize W' := by
  intro σ
  let κ : Gal(ℂ/ℚ) := { σ with commutes' := Fixes.rat σ }
  refine ⟨.of fun i j => if O.gal κ i = j then 1 else 0,
    Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · exact (w κ i j).trans (by simp [Matrix.mul_apply])
  · exact (w' κ i j).trans (by simp [Matrix.mul_apply])

theorem testMinus_vec (W : PureWitness O m V) (x) :
    W.testMinus *ᵥ (x ∘ Sum.inr) =
      (2 : ℂ)⁻¹ • (W.test *ᵥ x - W.antiTest *ᵥ x) := by
  rw [W.test_signs, W.antiTest_signs]
  funext f
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem minus_iso_vec (W : PureWitness O m V) (W' : PureWitness O m V') (x) :
    W'.testMinus *ᵥ (((W.iso W').val *ᵥ x) ∘ Sum.inr) =
      W.testMinus *ᵥ (x ∘ Sum.inr) := by
  rw [testMinus_vec, testMinus_vec, W.test_iso_vec, W.anti_iso_vec]

theorem ExactFormula.canonical (W' : PureWitness O m V') {x u}
    (e : W.ExactFormula x u) (hx : W.MinusGenerator x) :
    ∃ y, W'.MinusGenerator y ∧ W'.ExactFormula y ((W.iso W').val *ᵥ u) := by
  let z : O.Ax → ℂ := Sum.elim 0 x
  have rz : IsRationalPoint ℚ z := by
    intro σ hσ
    ext (i | i)
    · exact map_zero σ
    · exact congrFun (hx.1 σ hσ) i
  refine ⟨((W.iso W').val *ᵥ z) ∘ Sum.inr, ⟨?_, ?_⟩, fun f => ?_⟩
  · intro σ hσ
    have t : twist σ ((W.iso W').val *ᵥ z) = (W.iso W').val *ᵥ z := by
      rw [twist_matrix_mulVec, W.rat_iso W' σ hσ, rz σ hσ]
    exact funext fun i => congrFun t (.inr i)
  · rw [minus_iso_vec]
    exact hx.2
  · rw [minus_iso_vec, minus_iso_vec]
    exact e f

theorem coeff_hom {a} (w : PureWitness O m V) (h : O.Equivariant a) :
    V.IsHom V (w.coeff a) := by
  refine RSys.isHom_iff_gen.mpr ⟨w.coeff_rat h, ?_⟩
  rintro (t | σ)
  · exact w.coeff_T a t
  · exact w.coeff_jump a σ.val

/-- Transfer an exact formula, allowing a coefficient unit and canonical
identification, and preserving the real condition. -/
theorem ExactFormula.move {x u y}
    (e : W.ExactFormula x u)
    (r : O.c.val *ᵥ u = twist conjGal u)
    (hx : W.MinusGenerator x) (hy : W'.MinusGenerator y)
    (h : ConstCosets (V.sum V')) (s : W.Synchronize W') :
    ∃ F : GL O.Ax ℂ, V.IsHom V' F.val ∧
      O.c.val *ᵥ (F.val *ᵥ u) = twist conjGal (F.val *ᵥ u) ∧
      W'.ExactFormula y (F.val *ᵥ u) := by
  obtain ⟨z,hz,ez⟩ := e.canonical W' hx
  obtain ⟨a,ha,n,p⟩ := ez.transfer hz hy
  let F := W'.coeffGL a n * W.iso W'
  have m : V.IsHom V' F.val := (W'.coeff_hom ha).comp (W.iso_hom W' h s)
  refine ⟨F,m,?_, by rwa [mulVec_mulVec] at p⟩
  rw [twist_matrix_mulVec, m.rat _ (.rat _), ← r, mulVec_mulVec, mulVec_mulVec]
  have q := m.jump_comm (σ := conjGal) (by rintro ⟨_,b,rfl⟩; exact Fixes.rat conjGal b)
  rw [W.jump_conj, W'.jump_conj] at q
  rw [q]

end PureWitness

end OAI.NumberTheory.Transcendence.MixedTate.Modular
