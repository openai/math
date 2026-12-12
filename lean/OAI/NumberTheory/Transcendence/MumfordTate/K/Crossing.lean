module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.Variables
public import OAI.NumberTheory.Transcendence.Groups.RSys.Translation
import OAI.NumberTheory.Transcendence.MumfordTate.K.Additive
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.TranslationFibers
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Principal
import Mathlib.Algebra.Algebra.Subalgebra.Matrix

/-!
# Variables for a square-zero extension

In an inclusion of principal categories with generic comparison, the period
ring extension is freely generated if the relative jumps differ from identity
by matrices flowing across a subobject (sending the whole space into that
subobject and killing the subobject).

Indeed we construct a matrix of generators T whose additive differences under
field automorphisms are precisely the jumps minus one. To do so only uses a
rational projector and a de Rham projector to the subobject. As the closure
of the jump set is defined over ℚ, this lets us extract variables by the
additive lemma.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set

variable {n : Type} [DecidableEq n] [Fintype n]

omit [DecidableEq n] in
public structure Crossing (S : Submodule ℂ (n → ℂ)) (M : Matrix n n ℂ) : Prop where
  lands (v : n → ℂ) : M *ᵥ v ∈ S
  kill {v : n → ℂ} : v ∈ S → M *ᵥ v = 0

variable {S : Submodule ℂ (n → ℂ)}

omit [DecidableEq n] in
lemma Crossing.mul {M N : Matrix n n ℂ} (hM : Crossing S M) (hN : Crossing S N) :
    M * N = 0 := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [← mulVec_mulVec, hM.kill (hN.lands _), zero_mulVec]

omit [DecidableEq n] in
lemma DefinedOver.exists_projector {K : Type} [Field K] [Algebra K ℂ]
    (h : DefinedOver K (SetLike.coe S)) :
    ∃ b : Matrix n n ℂ, IsRationalPoint K b ∧ (∀ v, b *ᵥ v ∈ S) ∧
      ∀ v ∈ S, b *ᵥ v = v := by
  obtain ⟨A, hA, hi, he⟩ := h.exists_minj_range (Fintype.card_fin _).symm
  obtain ⟨B, hB, hb⟩ := hA.exists_leftInverse hi
  rw [← he]
  refine ⟨A * B, ?_, fun v => ⟨B *ᵥ v, mulVec_mulVec v A B⟩, ?_⟩
  · intro σ hσ
    rw [twist_matrix_mul, hA σ hσ, hB σ hσ]
  · rintro _ ⟨v,rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc, hb, Matrix.mul_one]

lemma IsRationalPoint.in_matrix {K : Type} [Field K] [Algebra K ℂ] {b : Matrix n n ℂ}
    (h : IsRationalPoint K b) {A : Subalgebra K ℂ} : b ∈ A.matrix := by
  intro i j
  obtain ⟨c,hc⟩ := isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp h i j)
  exact hc ▸ A.algebraMap_mem c

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} {X : RSys K I n}

lemma IsSub.exists_crossing (hs : X.IsSub S) :
    ∃ T ∈ X.palg.matrix, Crossing S T ∧
      ∀ σ, Fixes σ K → Crossing S ((X.jump σ).val - 1) →
        twist σ T = T + ((X.jump σ).val - 1) := by
  obtain ⟨b, hb, lb, rb⟩ := (hs.defined.of_rat K).exists_projector
  obtain ⟨d, hd, ld, rd⟩ := hs.defined_dR.exists_projector
  let a := (X.P⁻¹).val * d * X.P.val
  have la v : a *ᵥ v ∈ S := by
    rw [← X.P_mem_dRSub, mulVec_mulVec]
    rw [show X.P.val * a = d * X.P.val by
      unfold a; rw [← mul_assoc, ← mul_assoc, Units.mul_inv, _root_.one_mul]]
    rw [← mulVec_mulVec]
    exact ld _
  have ra v (hv : v ∈ S) : a *ᵥ v = v := by
    unfold a
    rw [← mulVec_mulVec, ← mulVec_mulVec, rd _ ((X.P_mem_dRSub _ _).mpr hv),
      mulVec_mulVec, Units.inv_mul, one_mulVec]

  refine ⟨a - b, sub_mem ?_ hb.in_matrix, ⟨?_, ?_⟩, ?_⟩
  · exact mul_mem (mul_mem (matrixAlg_inv_mem K X.P) hd.in_matrix)
      (matrixAlg_mem K X.P)
  · intro v
    rw [sub_mulVec]
    exact sub_mem (la v) (lb v)
  · intro v hv
    rw [sub_mulVec, ra v hv, rb v hv, sub_self]
  · intro σ hσ hj
    let g := X.jump σ
    have e : twist σ a = (g⁻¹).val * a * g.val := by
      unfold a g
      rw [twist_mul, twist_mul, hd σ hσ]
      change (twist σ X.P⁻¹).val * d * (twist σ X.P).val = _
      rw [twist_inv, ← X.P_mul_jump, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    have ga : g.val * a = a := by
      rw [← sub_eq_zero, ← sub_one_mul, ext_iff_mulVec]
      intro v
      rw [← mulVec_mulVec, zero_mulVec]
      exact hj.kill (la v)
    have ia : (g⁻¹).val * a = a := by
      conv_lhs => rw [← ga, ← mul_assoc, Units.inv_mul, Matrix.one_mul]
    have ag : a * g.val - a = g.val - 1 := by
      rw [← mul_sub_one, ext_iff_mulVec]
      intro v
      rw [← mulVec_mulVec, ra _ (hj.lands v)]
    rw [twist_sub, hb σ hσ, e, ia, ← ag]
    abel

variable {m : Type} [DecidableEq m] [Fintype m] {Y : RSys K I m}

namespace GeneratedBy

variable (h : Y.GeneratedBy X)
variable {T : Matrix n n ℂ}

include h

lemma gen_of_crossing (hx : X.Generic) (hm : T ∈ X.palg.matrix)
    (ht : Crossing S T)
    (hj : ∀ σ, Fixes σ Y.pfld → Crossing S ((X.jump σ).val - 1))
    (he : ∀ σ, Fixes σ Y.pfld → twist σ T = T + ((X.jump σ).val - 1)) :
    X.palg = Y.palg ⊔ Algebra.adjoin K (range (fun i : n × n => T i.1 i.2)) := by
  let u : GL n ℂ := {
    val := 1 + T
    inv := 1 - T
    val_inv := by simp [add_mul, mul_sub, ht.mul ht]
    inv_val := by simp [mul_add, sub_mul, ht.mul ht] }
  have hr : IsRationalPoint Y.pfld (X.P * u⁻¹) := by
    intro σ hσ
    have hu : twist σ u = u * X.jump σ := by
      apply Units.ext
      change twist σ (1 + T) = (1 + T) * (X.jump σ).val
      have hz := ht.mul (hj σ hσ)
      rw [mul_sub_one, sub_eq_zero] at hz
      rw [twist_add, twist_one, he σ hσ, add_mul, hz, Matrix.one_mul]
      abel
    rw [twist_mul, ← P_mul_jump, twist_inv, hu, _root_.mul_inv_rev, mul_assoc,
      mul_inv_cancel_left]
  let A := Algebra.adjoin K (range (fun i : n × n => T i.1 i.2))
  have hA : A ≤ X.palg := Algebra.adjoin_le (range_subset_iff.mpr fun _ => hm _ _)
  have hT : T ∈ A.matrix := fun i j => Algebra.subset_adjoin ⟨(i,j), rfl⟩
  have hu : matrixAlg K u ≤ A :=
    matrixAlg_le_iff.mpr ⟨add_mem (one_mem _) hT, sub_mem (one_mem _) hT⟩
  have le : matrixAlg K (X.P * u⁻¹) ≤ Y.palg := by
    rw [← h.contract_palg hx]
    refine le_inf (matrixAlg_mul_le le_rfl (by rw [matrixAlg_inv]; exact hu.trans hA))
      (matrixAlg_le_toSubalgebra.mpr (matrixField_le_iff.mpr fun i j => ?_))
    exact isRationalPoint_iff_mem.mp (isRationalPoint_matrix_iff.mp
      (isRationalPoint_gl_iff.mp hr) _ _)

  refine le_antisymm ?_ (sup_le h.matrixAlg_le hA)
  simpa using matrixAlg_mul_le (le.trans le_sup_left) (hu.trans le_sup_right)

lemma defined_shifts (hx : X.Generic)
    (he : ∀ σ, Fixes σ Y.pfld → twist σ T = T + ((X.jump σ).val - 1)) :
    DefinedOver ℚ (shiftLocus Y.pfld (fun i : n × n => T i.1 i.2)) := by
  let f (g : GL n ℂ) (i : n × n) := (g.val - 1) i.1 i.2
  have hf : Regular f := regular_pi fun i =>
    (regular_units_val.sub regular_const).matrix_apply i.1 i.2
  have heq : EquivariantOver ℚ f := by
    intro σ hσ g
    funext i
    simp [f, one_apply]
    rfl
  let r : h.proj.ker → _ := f ∘ Subtype.val ∘ Subtype.val
  have hr : Regular r := hf.comp (regular_subtype_val.comp regular_subtype_val)
  unfold shiftLocus
  have e (σ : ℂ ≃ₐ[Y.pfld] ℂ) :
      twist σ.toRingEquiv (fun i : n × n => T i.1 i.2) - (fun i : n × n => T i.1 i.2)
        = r (h.relJump σ) := by
    funext i
    exact congrArg (fun z : Matrix n n ℂ => z i.1 i.2)
      (sub_eq_iff_eq_add'.mpr (he _ (fixes_algEquiv σ)))
  rw [funext e]
  change DefinedOver ℚ (zClosure (range (r ∘ h.relJump)))
  rw [range_comp, ← hr.zClosure_image_zClosure, h.zClosure_range_relJump hx]
  unfold r
  rw [image_comp, image_comp, image_univ, Subtype.range_val]
  exact (h.definedOver_image_proj_ker.image heq).zClosure

public lemma variables_of_crossing (hx : X.Generic)
    (hs : X.IsSub S)
    (hj : ∀ σ, Fixes σ Y.pfld → Crossing S ((X.jump σ).val - 1)) :
    ∃ s, Pred.Variables Y.Principal X.Principal s := by
  obtain ⟨T, hm, ht, he⟩ := hs.exists_crossing
  have e σ (hσ : Fixes σ Y.pfld) := he σ (hσ.of_tower K) (hj σ hσ)
  obtain ⟨s, hai, hgen⟩ := additive_variables (h.contract_palg hx)
    (h.gen_of_crossing hx hm ht hj e)
    ((h.defined_shifts hx e).of_rat K)
  refine ⟨s, .mk' ?_ ?_⟩
  · rw [periodField_principal]
    exact hai
  · rw [periodRing_principal, periodRing_principal]
    exact hgen

end GeneratedBy
end RSys
end OAI.NumberTheory.Transcendence.Groups
