module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TensorIsoEval
public import OAI.NumberTheory.Transcendence.Groups.RSys.Cyclic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
public import OAI.NumberTheory.Transcendence.Groups.Group.Model
public import OAI.NumberTheory.Transcendence.Groups.Moment

/-!
# A tensor isomorphism gives a point satisfying all relations

The key step: transfer vanishing of a matrix coefficient. This works
even for points valued in an arbitrary test ring. The input vector must
be rational over ℚ so we can take the subobject it generates. Then
use linearization to get vanishing of every relation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {F : Type} [Field F] [Algebra F ℂ] {R : Type*} [CommRing R] [Algebra F R]

section
variable (F R)

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
lemma matOver_mulVec {A : Matrix m n ℂ} (h : IsRationalPoint F A) (x : n → ℂ) :
    matOver F R A *ᵥ (scalarOver F R ∘ x) = scalarOver F R ∘ (A *ᵥ x) := by
  funext
  simp only [Function.comp_apply, mulVec, dotProduct, matOver_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ =>
    (scalarOver_mul F R (isRationalPoint_matrix_iff.mp h _ _)).symm

omit [DecidableEq n] [DecidableEq m] [Fintype n] in
lemma vecMul_matOver {A : Matrix m n ℂ} (h : IsRationalPoint F A) (x : m → ℂ) :
    (scalarOver F R ∘ x) ᵥ* matOver F R A = scalarOver F R ∘ (x ᵥ* A) := by
  funext
  simp only [Function.comp_apply, vecMul, dotProduct, matOver_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ =>
    (scalarOver_mul' F R (isRationalPoint_matrix_iff.mp h _ _)).symm

@[simp]
lemma scalarOver_intCast (x : ℤ) : scalarOver F R (x : ℂ) = x := by
  simpa using scalarOver_algebraMap F R (x : F)

end

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}

namespace Coordinates

variable (c : Coordinates K I F) (X : RSys K I n)

/-- Complex torsor of comparisons from Betti to these coordinates. -/
def locus : Set (GL n ℂ) :=
  (c.frame X * ·) '' (X.group : Set (GL n ℂ))

@[simp]
lemma betti_locus : (betti K I).locus X = X.group := by simp [locus]

@[simp]
lemma deRham_locus : (deRham K I).locus X = X.torsor := X.torsor_eq_image.symm

lemma locus_eval (e : TensorExpr) :
    c.locus (X.eval e) = e.eval '' c.locus X := by
  simp only [locus, frame_eval, group_eval, Subgroup.coe_map, Set.image_image, map_mul]

variable {X} {Y : RSys K I m}

lemma vecMul_read_zero {i : Matrix n m ℂ} (hi : Y.IsHom X i) (v w : n → ℂ)
    (hv : i.mulVecLin.range ≤ glOrbitSpan X.group {v})
    (hw : ∀ g ∈ c.locus X, w ⬝ᵥ (g.val *ᵥ v) = 0) :
    (scalarOver F R ∘ w) ᵥ* c.read R Y X i = 0 := by
  let l : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun z := w ⬝ᵥ ((c.frame X).val *ᵥ z)
      map_add' := by intros; simp [mulVec_add]
      map_smul' := by intros; simp [mulVec_smul, dotProduct_smul] }
  have hl (z : m → ℂ) : l (i *ᵥ z) = 0 := by
    apply eq_of_mem_glOrbitSpan X.group {v} (f := l) (g := 0) (hv ⟨z, rfl⟩)
    rintro a ha _ rfl
    change w ⬝ᵥ ((c.frame X).val *ᵥ _) = 0
    rw [mulVec_mulVec]
    exact hw _ ⟨a, ha, rfl⟩
  have e : w ᵥ* ((c.dummy Y).dR (c.dummy X) i) = 0 := by
    unfold dR
    funext j
    rw [← mul_one ((_ ᵥ* _) j), ← dotProduct_single, ← dotProduct_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec]
    exact hl _
  rw [read, vecMul_matOver F R (c.rat_dR hi), e]
  exact funext fun _ => map_zero _

end Coordinates

namespace Pred.TensorIso

variable {p : Pred K I} {c : Coordinates K I F} [Algebra ℚ R]
variable (hp : p.TensorClosed) (τ : p.TensorIso (.betti K I) c R) {X : RSys K I n}

include hp

lemma coeff_zero (hx : p X) (v w : n → ℂ) (hv : IsRationalPoint ℚ v)
    (hw : ∀ g ∈ c.locus X, w ⬝ᵥ (g.val *ᵥ v) = 0) :
    (scalarOver F R ∘ w) ⬝ᵥ ((τ.atObj X hx).val *ᵥ (scalarOver ℚ R ∘ v)) = 0 := by
  have hd : DefinedOver ℚ ({v} : Set (n → ℂ)) := by
    rintro σ hσ _ rfl
    exact hv σ hσ
  obtain ⟨u, Y, i, hi, hi', hr⟩ := (X.isSub_glOrbitSpan hd).exists_mono
  have hy : p Y := hp.subquotient hx (.of_mono hi hi')
  have hv' : v ∈ i.mulVecLin.range := hr.symm ▸ mem_glOrbitSpan X.group {v} rfl
  obtain ⟨z, hz : i *ᵥ z = v⟩ := hv'
  have e : scalarOver ℚ R ∘ v =
      (Coordinates.betti K I).read R Y X i *ᵥ (scalarOver ℚ R ∘ z) := by
    rw [Coordinates.read_betti, matOver_mulVec ℚ R hi.rat, hz]
  rw [e, mulVec_mulVec, ← τ.natural hi hy hx, ← mulVec_mulVec, dotProduct_mulVec,
    c.vecMul_read_zero hi v w hr.le hw, zero_dotProduct]

lemma atObj_mem_modelPoints (hx : p X) :
    τ.atObj X hx ∈ modelPoints F (c.locus X) R := by
  intro f hf
  let l : List n := Finset.univ.toList
  let μ := Moment.full l f.totalDegree
  obtain ⟨w, he : μ.expand w = f⟩ :=
    (Moment.exists_expand_full_iff (l := l) (by simp [l]) _ f).mpr le_rfl
  let w' := algebraMap F ℂ ∘ w
  let v : μ.idx → ℂ := fun j => μ.input j
  have hw : ∀ g ∈ c.locus (X.eval μ.e), w' ⬝ᵥ (g.val *ᵥ v) = 0 := by
    rw [Coordinates.locus_eval]
    rintro _ ⟨g, hg, rfl⟩
    have h : MvPolynomial.aeval (glEntries g) (μ.expand w) = 0 := he.symm ▸ hf g hg
    have works : μ.Works g := Moment.works_full ..
    rw [Moment.aeval_expand, ← works.input_eq] at h
    exact h
  have hv : IsRationalPoint ℚ v := fun σ _ => funext fun _ => map_intCast σ _
  have h := coeff_zero hp τ (hp.eval hx μ.e) v w' hv hw
  have e₁ : scalarOver F R ∘ w' = algebraMap F R ∘ w :=
    funext fun _ => scalarOver_algebraMap F R _
  have e₂ : scalarOver ℚ R ∘ v = fun j => (μ.input j : R) :=
    funext fun _ => scalarOver_intCast ℚ R _
  have works : μ.Works (τ.atObj X hx) := Moment.works_full ..
  rw [← he, Moment.aeval_expand, ← works.input_eq]
  rwa [τ.atObj_eval hp hx, e₁, e₂] at h

end Pred.TensorIso
end RSys
end OAI.NumberTheory.Transcendence.Groups
