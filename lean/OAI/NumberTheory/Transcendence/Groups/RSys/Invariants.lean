module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup

/-!
# Invariants, evaluation and coevaluation

Invariant vectors (morphisms from the unit) in a system. Morphisms as invariants
via vectorization. Evaluation and coevaluation matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker

/-! ## Vectorization and evaluation -/

section

variable {R : Type*} [CommRing R] {n m : Type*}
variable [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- Matrix of coevaluation (identity tensor). -/
def matCoev (n R : Type*) [DecidableEq n] [Zero R] [One R] :
    Matrix (n × n) Unit R :=
  replicateCol Unit (vec 1)

/-- Matrix of evaluation (dot product). -/
def matEv (n R : Type*) [DecidableEq n] [Zero R] [One R] :
    Matrix Unit (n × n) R :=
  (matCoev n R)ᵀ

lemma matEv_mulVec_vec (A : Matrix n n R) (u) :
    (matEv n R *ᵥ A.vec) u = A.trace := by
  change vec 1 ⬝ᵥ A.vec = _
  rw [vec_dotProduct_vec, transpose_one, Matrix.one_mul]

lemma matEv_mulVec_vecTensor (x y : n → R) (u) :
    (matEv n R *ᵥ vecTensor x y) u = x ⬝ᵥ y := by
  have : vecTensor x y = vec (vecMulVec y x) := funext fun _ => mul_comm _ _
  rw [this, matEv_mulVec_vec, trace_vecMulVec, dotProduct_comm]

lemma glTens_dual_vec (g : GL n R) (h : GL m R) (f : Matrix m n R) :
    (glTens (glDual g, h)).val *ᵥ f.vec = vec (h.val * f * (g⁻¹).val) :=
  kronecker_mulVec_vec _ _ _

lemma glTens_dual_vec_iff (g : GL n R) (h : GL m R) (f f' : Matrix m n R) :
    (glTens (glDual g, h)).val *ᵥ f.vec = f'.vec ↔ f' * g.val = h.val * f := by
  rw [glTens_dual_vec, vec_inj, gl_mul_inv_eq, eq_comm]

lemma mul_matCoev_iff (g h : GL n R) :
    (glTens (g, h)).val * matCoev n R = matCoev n R ↔ h = glDual g := by
  rw [matCoev, ← replicateCol_mulVec, replicateCol_injective.eq_iff]
  have H := glTens_dual_vec_iff (glDual g) h 1 1
  rw [Matrix.one_mul, Matrix.mul_one] at H
  exact H.trans (eq_comm.trans Units.ext_iff.symm)

lemma matEv_mul_iff (g h : GL n R) :
    matEv n R * (glTens (g, h)).val = matEv n R ↔ h = glDual g := by
  rw [← transpose_inj, transpose_mul]
  change (glTens ((glDual g)⁻¹, (glDual h)⁻¹)).val * matCoev n R = matCoev n R ↔ _
  rw [mul_matCoev_iff, map_inv, _root_.inv_inj]
  exact ⟨fun e => congrArg glDual e, fun e => congrArg glDual e⟩

omit [Fintype n] in
lemma map_matCoev {S : Type*} [CommRing S] (σ : R →+* S) :
    (matCoev n R).map σ = matCoev n S := by
  ext a b
  exact congrFun (congrFun (Matrix.map_one σ σ.map_zero σ.map_one) a.2) a.1

omit [Fintype n] in
lemma map_matEv {S : Type*} [CommRing S] (σ : R →+* S) :
    (matEv n R).map σ = matEv n S :=
  congrArg transpose (map_matCoev σ)

end

/-! ## Rational points -/

section
variable {K : Type} [Field K] [Algebra K ℂ] {m n : Type}

lemma twist_vec (σ : GalC) (f : Matrix m n ℂ) :
    twist σ f.vec = vec (twist σ f) := rfl

lemma isRationalPoint_matrix_vec_iff (f : Matrix m n ℂ) :
    IsRationalPoint K f.vec ↔ IsRationalPoint K f := by
  simp only [IsRationalPoint, twist_vec, vec_inj]

lemma twist_replicateCol (σ : GalC) (v : n → ℂ) :
    twist σ (replicateCol m v) = replicateCol m (twist σ v) := rfl

lemma isRationalPoint_replicateCol_iff [Nonempty m] (v : n → ℂ) :
    IsRationalPoint K (replicateCol m v) ↔ IsRationalPoint K v := by
  simp only [IsRationalPoint, twist_replicateCol, replicateCol_injective.eq_iff]

variable [DecidableEq n] [Fintype n]

lemma zClosed_stabilizer_vec (v : n → ℂ) :
    ZClosed (SetLike.coe (MulAction.stabilizer (GL n ℂ) v)) :=
  (regular_units_val.matrix_mulVec regular_const).zClosed_eq regular_const

lemma IsRationalPoint.definedOver_stabilizer_vec {v : n → ℂ} (h : IsRationalPoint K v) :
    DefinedOver K (SetLike.coe (MulAction.stabilizer (GL n ℂ) v)) := by
  intro σ hσ g hg
  change g.val *ᵥ v = v at hg
  have he := congrArg (twist σ) hg
  rw [twist_matrix_mulVec, h σ hσ] at he
  exact he

end

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable (X : RSys K I n) (Y : RSys K I m)

/-- Invariant (as a morphism from the unit object). Includes rationality. -/
def IsInvariant (v : n → ℂ) : Prop :=
  (unit K I).IsHom X (replicateCol Unit v)

lemma dR_replicateCol (v : n → ℂ) :
    (unit K I).dR X (replicateCol Unit v) = replicateCol Unit (X.P.val *ᵥ v) := by
  rw [dR_eq_iff, unit_P, Units.val_one, Matrix.mul_one, replicateCol_mulVec]

variable {X Y} {v : n → ℂ}

lemma IsInvariant.isHom (h : X.IsInvariant v) :
    (unit K I).IsHom X (replicateCol Unit v) := h

lemma isInvariant_iff_gen :
    X.IsInvariant v ↔
      IsRationalPoint ℚ v ∧ ∀ i, (X.gen i).val *ᵥ v = v := by
  simp only [IsInvariant, isHom_iff_gen, isRationalPoint_replicateCol_iff,
    unit_gen, Units.val_one, Matrix.mul_one, ← replicateCol_mulVec,
    replicateCol_injective.eq_iff]
  exact and_congr_right fun _ => forall_congr' fun _ => eq_comm

namespace IsInvariant

lemma rat (h : X.IsInvariant v) : IsRationalPoint ℚ v :=
  (isInvariant_iff_gen.mp h).1

lemma rat_dR (h : X.IsInvariant v) : IsRationalPoint K (X.P.val *ᵥ v) := by
  have hv := h.isHom.rat_dR
  rwa [dR_replicateCol, isRationalPoint_replicateCol_iff] at hv

lemma fixed_gen (h : X.IsInvariant v) (i : Gen K I) :
    (X.gen i).val *ᵥ v = v :=
  (isInvariant_iff_gen.mp h).2 i

lemma fixed (h : X.IsInvariant v) (i : I) :
    (X.T i).val *ᵥ v = v :=
  h.fixed_gen (.inl i)

lemma fixed_group (h : X.IsInvariant v) {g : GL n ℂ} (hg : g ∈ X.group) :
    g.val *ᵥ v = v :=
  X.group_minimal (zClosed_stabilizer_vec v) h.rat.definedOver_stabilizer_vec
    (fun i => h.fixed_gen i) hg

lemma torsor_mulVec (h : X.IsInvariant v) {q : GL n ℂ} (hq : q ∈ X.torsor) :
    q.val *ᵥ v = X.P.val *ᵥ v := by
  rw [torsor_eq_image] at hq
  obtain ⟨g, hg, rfl⟩ := hq
  rw [Units.val_mul, ← mulVec_mulVec, h.fixed_group hg]

lemma map (h : X.IsInvariant v) {f : Matrix m n ℂ} (hf : X.IsHom Y f) :
    Y.IsInvariant (f *ᵥ v) := by
  rw [IsInvariant, replicateCol_mulVec]
  exact hf.comp h

lemma mk (hv : IsRationalPoint ℚ v)
    (hd : IsRationalPoint K (X.P.val *ᵥ v)) (h : ∀ i, (X.T i).val *ᵥ v = v) :
    X.IsInvariant v := by
  refine ⟨(isRationalPoint_replicateCol_iff _).mpr hv, ?_, fun i => ?_⟩
  · rwa [dR_replicateCol, isRationalPoint_replicateCol_iff]
  · rw [unit_T, Units.val_one, Matrix.mul_one, ← replicateCol_mulVec, h]

lemma tens (h : X.IsInvariant v) {w : m → ℂ} (h' : Y.IsInvariant w) :
    (X.tens Y).IsInvariant (vecTensor v w) := by
  refine isInvariant_iff_gen.mpr ⟨h.rat.vecTensor h'.rat, fun i => ?_⟩
  rw [tens_gen, glTens_val, kronecker_mulVec_vecTensor, h.fixed_gen, h'.fixed_gen]

end IsInvariant

lemma isInvariant_iff :
    X.IsInvariant v ↔ IsRationalPoint ℚ v ∧ IsRationalPoint K (X.P.val *ᵥ v) ∧
      ∀ i, (X.T i).val *ᵥ v = v :=
  ⟨fun h => ⟨h.rat, h.rat_dR, h.fixed⟩,
    fun h => .mk h.1 h.2.1 h.2.2⟩

lemma isInvariant_iff_group :
    X.IsInvariant v ↔ IsRationalPoint ℚ v ∧ ∀ g ∈ X.group, g.val *ᵥ v = v :=
  ⟨fun h => ⟨h.rat, fun _ => h.fixed_group⟩,
    fun h => isInvariant_iff_gen.mpr ⟨h.1, fun i => h.2 _ (X.gen_mem_group i)⟩⟩

lemma IsInvariant.span (h : X.IsInvariant v) : X.IsSub (ℂ ∙ v) := by
  refine isSub_iff_gen.mpr ⟨h.rat.definedOver_span, fun i => ?_⟩
  rw [matStable_span_singleton_iff, h.fixed_gen]
  exact Submodule.mem_span_singleton_self v

lemma mem_span_isInvariant :
    v ∈ Submodule.span ℂ {w | X.IsInvariant w} ↔ ∀ g ∈ X.group, g.val *ᵥ v = v := by
  let S := ⨅ (g : GL n ℂ) (_ : g ∈ X.group), (g.val - 1).mulVecLin.ker
  have hS (w) : w ∈ S ↔ ∀ g ∈ X.group, g.val *ᵥ w = w := by
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec,
      one_mulVec, sub_eq_zero]
  have hd : DefinedOver ℚ (SetLike.coe S) := by
    intro σ hσ w hw
    apply (hS _).mpr
    intro g hg
    apply twist_injective σ.symm
    rw [twist_matrix_mulVec, twist_symm_twist]
    exact (hS w).mp hw (twist σ.symm g) (X.definedOver_group _ hσ.symm hg)
  have he : {w | X.IsInvariant w} = {w | w ∈ S ∧ IsRationalPoint ℚ w} :=
    Set.ext fun w => isInvariant_iff_group.trans (and_comm.trans (and_congr (hS w).symm .rfl))
  rw [he, hd.span_rat]
  exact hS v

/-! ## Duality -/

lemma P_mulVec_vec (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    (X.dual.tens Y).P.val *ᵥ f.vec = vec (X.dR Y f) :=
  glTens_dual_vec _ _ _

lemma isInvariant_vec_iff {f : Matrix m n ℂ} :
    (X.dual.tens Y).IsInvariant f.vec ↔ X.IsHom Y f := by
  simp only [isInvariant_iff_gen, isRationalPoint_matrix_vec_iff, tens_gen, dual_gen,
    glTens_dual_vec_iff, isHom_iff_gen]

lemma IsHom.isInvariant_vec {f : Matrix m n ℂ} (h : X.IsHom Y f) :
    (X.dual.tens Y).IsInvariant f.vec :=
  isInvariant_vec_iff.mpr h

variable (X)

lemma isHom_matCoev :
    (unit K I).IsHom (X.dual.tens X) (matCoev n ℂ) :=
  X.isHom_id.isInvariant_vec

lemma dR_matCoev :
    (unit K I).dR (X.dual.tens X) (matCoev n ℂ) = matCoev n ℂ := by
  rw [dR_eq_iff, unit_P, Units.val_one, Matrix.mul_one, tens_P, dual_P]
  exact ((mul_matCoev_iff ..).mpr rfl).symm

lemma isHom_matEv :
    (X.tens X.dual).IsHom (unit K I) (matEv n ℂ) := by
  refine isHom_iff_gen.mpr ⟨fun σ _ => map_matEv σ.toRingHom, fun i => ?_⟩
  rw [unit_gen, Units.val_one, Matrix.one_mul, tens_gen, dual_gen, matEv_mul_iff]

lemma dR_matEv :
    (X.tens X.dual).dR (unit K I) (matEv n ℂ) = matEv n ℂ := by
  rw [dR_eq_iff, unit_P, Units.val_one, Matrix.one_mul, tens_P, dual_P, matEv_mul_iff]

end RSys
end OAI.NumberTheory.Transcendence.Groups
