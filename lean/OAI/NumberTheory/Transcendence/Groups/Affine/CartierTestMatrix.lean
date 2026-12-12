module

public import OAI.NumberTheory.Transcendence.Groups.Affine.CartierTest
public import OAI.NumberTheory.Transcendence.Groups.Affine.Units
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates

/-!
# Test points of matrices and GL

The functor of points of the general linear group from its coordinate algebra agrees
with the matrix description. Likewise for the multiplicative group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set
open scoped TensorProduct


variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]
variable {A B C : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [CommRing C] [Algebra ℂ C]

namespace TestPoint

def scalar (p : TestPoint ℂ A) : A := p.hom regular_id.coord

theorem bijective_scalar : Function.Bijective (scalar (A := A)) := by
  refine ⟨fun p q h => TestPoint.ext (coords_complex_hom_ext h), fun a => ?_⟩
  have hX : polyEquivCoords Polynomial.X = regular_id.coord :=
    Polynomial.aeval_X _
  refine ⟨⟨(Polynomial.aeval a).comp polyEquivCoords.symm.toAlgHom⟩, ?_⟩
  change Polynomial.aeval a (polyEquivCoords.symm _) = _
  rw [← hX, AlgEquiv.symm_apply_apply, Polynomial.aeval_X]

@[simp] theorem scalar_of (z : ℂ) : (of A z).scalar = algebraMap ℂ A z := rfl

@[simp] theorem scalar_post (φ : A →ₐ[ℂ] B) (p : TestPoint ℂ A) :
    (p.post φ).scalar = φ p.scalar := rfl

theorem scalar_map {f : X → ℂ} (hf : Regular f) (p : TestPoint X A) :
    (p.map hf).scalar = p.hom hf.coord := rfl

@[simp] theorem scalar_mul (p q : TestPoint ℂ A) :
    (p*q).scalar = p.scalar * q.scalar := by
  exact hom_pair_mul p q regular_id.coord regular_id.coord

variable (A) in
def scalarEquiv : TestPoint ℂ A ≃* A where
  __ := Equiv.ofBijective scalar bijective_scalar
  map_mul' := scalar_mul

/-! ## Principal charts -/

theorem chart_injective {f : X → Y} {d : Y → ℂ} (h : PrincipalChart f d) :
    Function.Injective (map (A := A) h.regular) := by
  intro p q he
  exact TestPoint.ext (h.algHom_ext (congrArg hom he))

theorem mem_range_chart {f : X → Y} {d : Y → ℂ} (h : PrincipalChart f d)
    {p : TestPoint Y A} :
    p ∈ range (map h.regular) ↔ IsUnit (p.map h.regular_d).scalar := by
  constructor
  · rintro ⟨q,rfl⟩
    exact h.isUnit_pull.map q.hom
  · intro hu
    obtain ⟨φ,hφ⟩ := h.exists_algHom (φ := p.hom) hu
    exact ⟨⟨φ⟩, TestPoint.ext hφ⟩

variable {M : Type*} [Monoid M]

variable [Monoid X] [RegularMul X] in
def unitsLift (e : TestPoint X A ≃* M) : TestPoint Xˣ A →* Mˣ :=
  (e.toMonoidHom.comp (mapHom (f := Units.coeHom X) A regular_units_val)).toHomUnits

theorem unitsLift_bijective [Monoid X] [RegularMul X] (e : TestPoint X A ≃* M)
    {d : X → ℂ} (h : PrincipalChart (Units.val : Xˣ → X) d)
    (hd : ∀ p, IsUnit (e p) → IsUnit (p.map h.regular_d).scalar) :
    Function.Bijective (unitsLift e) := by
  constructor
  · intro p q he
    exact chart_injective h (e.injective (congrArg Units.val he))
  · intro u
    obtain ⟨p,hp⟩ := e.surjective u.val
    obtain ⟨q,rfl⟩ := (mem_range_chart h).mpr (hd p (hp.symm ▸ u.isUnit))
    exact ⟨q,Units.ext hp⟩

variable (A) in
def unitsEquiv : TestPoint ℂˣ A ≃* Aˣ :=
  .ofBijective (unitsLift (scalarEquiv A))
    (unitsLift_bijective (scalarEquiv A) principalChart_units (fun _ hu => hu))

theorem unitsEquiv_val (p : TestPoint ℂˣ A) :
    (unitsEquiv A p).val = (p.map regular_units_val).scalar := rfl

/-! ## Matrices -/

variable {m n k : Type}

def vector (p : TestPoint (n → ℂ) A) : n → A := fun i => (p.eval i).scalar

@[simp] theorem vector_of (v : n → ℂ) :
    (of A v).vector = algebraMap ℂ A ∘ v := rfl

@[simp] theorem vector_post (φ : A →ₐ[ℂ] B) (p : TestPoint (n → ℂ) A) :
    (p.post φ).vector = φ ∘ p.vector := rfl

theorem vector_map {f : X → n → ℂ} (hf : Regular f) (p : TestPoint X A) (i : n) :
    (p.map hf).vector i = p.hom ((regular_apply i).comp hf).coord := rfl

theorem bijective_vector [Finite n] :
    Function.Bijective (vector (n := n) (A := A)) :=
  ((piEquiv _ A).trans (Equiv.piCongrRight (fun _ => (scalarEquiv A).toEquiv))).bijective

def matrix (p : TestPoint (Matrix m n ℂ) A) : Matrix m n A :=
  Matrix.of fun i j => p.hom ((regular_id (X := Matrix m n ℂ)).matrix_apply i j).coord

theorem bijective_matrix [Finite m] [Finite n] :
    Function.Bijective (matrix (m := m) (n := n) (A := A)) :=
  ((piEquiv (fun _ : m => n → ℂ) A).trans
    (Equiv.piCongrRight (fun _ => Equiv.ofBijective vector bijective_vector))).bijective

def matrixEquiv (m n : Type) [Finite m] [Finite n] (A : Type*) [CommRing A] [Algebra ℂ A] :
    TestPoint (Matrix m n ℂ) A ≃ Matrix m n A :=
  Equiv.ofBijective matrix bijective_matrix

@[simp] theorem matrix_of (x : Matrix m n ℂ) :
    (of A x).matrix = x.map (algebraMap ℂ A) := rfl

@[simp] theorem matrix_post (φ : A →ₐ[ℂ] B) (p : TestPoint (Matrix m n ℂ) A) :
    (p.post φ).matrix = p.matrix.map φ := rfl

theorem matrix_map {f : X → Matrix m n ℂ} (hf : Regular f) (p : TestPoint X A)
    (i : m) (j : n) :
    (p.map hf).matrix i j = p.hom (hf.matrix_apply i j).coord := rfl

theorem generic_post_point (x : X) : (generic X).post (point x) = of ℂ x := rfl

theorem matrix_map_mul [Fintype n] {f : X → Matrix m n ℂ} {g : X → Matrix n k ℂ}
    (hf : Regular f) (hg : Regular g) (p : TestPoint X A) :
    (p.map (hf.matrix_mul hg)).matrix = (p.map hf).matrix * (p.map hg).matrix := by
  ext i j
  simp only [mul_apply, matrix_map, ← _root_.map_mul, ← _root_.map_sum]
  congr 1
  apply Subtype.ext
  funext x
  change (f x * g x) i j = point x (∑ a, _)
  rw [mul_apply, _root_.map_sum]
  rfl

variable [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
@[simp] theorem matrix_mul (p q : TestPoint (Matrix n n ℂ) A) :
    (p*q).matrix = p.matrix * q.matrix := by
  have := matrix_map_mul regular_fst regular_snd (p.pair q)
  rwa [fst_pair, snd_pair] at this

def matrixMulEquiv (n : Type) [Fintype n] [DecidableEq n] (A : Type*) [CommRing A] [Algebra ℂ A] :
    TestPoint (Matrix n n ℂ) A ≃* Matrix n n A where
  __ := matrixEquiv n n A
  map_mul' := matrix_mul

theorem matrix_det (p : TestPoint (Matrix n n ℂ) A) :
    (p.map principalChart_GL.regular_d).scalar = p.matrix.det := by
  let F := (generic (Matrix n n ℂ)).matrix
  have hd : principalChart_GL.regular_d.coord = F.det := by
    apply Subtype.ext
    funext x
    change x.det = point x F.det
    rw [AlgHom.map_det]
    rfl
  rw [scalar_map, hd, AlgHom.map_det]
  rfl

/-! ## General linear group -/

def glEquiv (n : Type) [Fintype n] [DecidableEq n] (A : Type*) [CommRing A] [Algebra ℂ A] :
    TestPoint (GL n ℂ) A ≃* GL n A :=
  .ofBijective (unitsLift (matrixMulEquiv n A))
    (unitsLift_bijective (matrixMulEquiv n A) principalChart_GL (by
      intro p hp
      rw [matrix_det]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hp))

def gl (p : TestPoint (GL n ℂ) A) : GL n A := glEquiv n A p

theorem bijective_gl : Function.Bijective (gl (n := n) (A := A)) := (glEquiv n A).bijective

theorem gl_val (p : TestPoint (GL n ℂ) A) :
    p.gl.val = (p.map regular_units_val).matrix := rfl

@[simp] theorem gl_of (x : GL n ℂ) :
    (of A x).gl = GeneralLinearGroup.map (algebraMap ℂ A) x := Units.ext rfl

theorem gl_of_complex (x : GL n ℂ) : (of ℂ x).gl = x := Units.ext rfl

@[simp] theorem gl_post (φ : A →ₐ[ℂ] B) (p : TestPoint (GL n ℂ) A) :
    (p.post φ).gl = GeneralLinearGroup.map φ.toRingHom p.gl := Units.ext rfl

@[simp] theorem gl_one : (1 : TestPoint (GL n ℂ) A).gl = 1 := _root_.map_one (glEquiv n A)

@[simp] theorem gl_mul (p q : TestPoint (GL n ℂ) A) :
    (p*q).gl = p.gl * q.gl := _root_.map_mul (glEquiv n A) p q

@[simp] theorem gl_inv (p : TestPoint (GL n ℂ) A) :
    (p⁻¹).gl = p.gl⁻¹ := map_inv (glEquiv n A) p

theorem gl_map {f : X → GL n ℂ} (hf : Regular f) (p : TestPoint X A)
    (i j : n) :
    (p.map hf).gl.val i j = p.hom (((regular_units_val.comp hf).matrix_apply i j).coord) := rfl

/-! ## Relation polynomials -/

def glEval (n : Type) [Fintype n] [DecidableEq n] :
    MvPolynomial (Bool × n × n) ℂ →ₐ[ℂ] coords (GL n ℂ) :=
  MvPolynomial.aeval (glEntries (generic (GL n ℂ)).gl)

theorem hom_glEval (p : TestPoint (GL n ℂ) A) (f : MvPolynomial (Bool × n × n) ℂ) :
    p.hom (glEval n f) = MvPolynomial.aeval (glEntries p.gl) f := by
  unfold glEval
  rw [← aeval_glEntries_map, ← gl_post, post_generic_hom]

theorem glEval_apply (f : MvPolynomial (Bool × n × n) ℂ) (x : GL n ℂ) :
    (glEval n f).val x = MvPolynomial.aeval (glEntries x) f := by
  have := hom_glEval (of ℂ x) f
  rwa [gl_of_complex] at this

theorem glEval_surjective : Function.Surjective (glEval n) := by
  intro g
  obtain ⟨f,hf⟩ := regular_GL_iff.mp (regular_iff.mpr g.prop)
  refine ⟨f,Subtype.ext (funext fun x => ?_)⟩
  rw [glEval_apply, hf]

variable {s : Set (GL n ℂ)}

theorem glEval_mem_vanishingIdeal {f : MvPolynomial (Bool × n × n) ℂ} :
    glEval n f ∈ vanishingIdeal s ↔ f ∈ GLRelations ℂ s := by
  simp [mem_vanishingIdeal, glEval_apply, mem_GLRelations]

theorem solves_iff_GLRelations {p : TestPoint (GL n ℂ) A} :
    p.Solves (vanishingIdeal s) ↔
      ∀ f ∈ GLRelations ℂ s, MvPolynomial.aeval (glEntries p.gl) f = 0 := by
  rw [solves_iff, glEval_surjective.forall]
  simp only [glEval_mem_vanishingIdeal, hom_glEval]

def subGL (p : TestPoint s A) : GL n A :=
  (p.map regular_subtype_val).gl

theorem subGL_injective : Function.Injective (subGL (s := s) (A := A)) :=
  bijective_gl.injective.comp (map_injective zInducing_subtype_val)

theorem mem_range_subGL {x : GL n A} :
    x ∈ range (subGL (s := s)) ↔
      ∀ f ∈ GLRelations ℂ s, MvPolynomial.aeval (glEntries x) f = 0 := by
  obtain ⟨p,rfl⟩ := bijective_gl.surjective x
  simp only [mem_range, subGL, bijective_gl.injective.eq_iff, ← solves_vanishingIdeal,
    solves_iff_GLRelations]

@[simp] theorem subGL_post (φ : A →ₐ[ℂ] B) (p : TestPoint s A) :
    (p.post φ).subGL = GeneralLinearGroup.map φ.toRingHom p.subGL :=
  gl_post φ (p.map regular_subtype_val)

/-! ## Products of GL -/

variable {ι : Type} {d : ι → Type} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

def piGL (p : TestPoint (∀ i, GL (d i) ℂ) A) (i : ι) : GL (d i) A :=
  (p.eval i).gl

theorem bijective_piGL [Finite ι] : Function.Bijective (piGL (d := d) (A := A)) :=
  ((piEquiv _ A).trans (Equiv.piCongrRight (fun i => (glEquiv (d i) A).toEquiv))).bijective

@[simp] theorem piGL_of (x : ∀ i, GL (d i) ℂ) (i : ι) :
    (of A x).piGL i = GeneralLinearGroup.map (algebraMap ℂ A) (x i) := gl_of _

@[simp] theorem piGL_post (φ : A →ₐ[ℂ] B) (p : TestPoint (∀ i, GL (d i) ℂ) A) (i : ι) :
    (p.post φ).piGL i = GeneralLinearGroup.map φ.toRingHom (p.piGL i) :=
  gl_post φ (p.eval i)

@[simp] theorem piGL_one : (1 : TestPoint (∀ i, GL (d i) ℂ) A).piGL = 1 :=
  funext fun _ => gl_one

@[simp] theorem piGL_mul (p q : TestPoint (∀ i, GL (d i) ℂ) A) :
    (p*q).piGL = p.piGL * q.piGL := by
  funext i
  simp [piGL]

end TestPoint
end OAI.NumberTheory.Transcendence.Groups
