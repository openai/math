module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models

/-!
# Archimedean positive metric cones
Geometry for the Borel/determinant argument (Paper 7; auxiliary PB).
Matrices are Gram (column convention); the left action on vectors
corresponds on metrics to *contragredient* conjugation.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant

open OAI.NumberTheory.Transcendence.Analytic NumberField Matrix
open scoped ComplexOrder ComplexConjugate

variable {F : Type} [Field F] {i j k : Type}

/-! ## Reality at real places -/

/-- A matrix over the local field at an archimedean place. -/
def LocalMat (v : InfinitePlace F) (A : Matrix i j ℂ) : Prop :=
  v.IsReal → ∀ a b, conj (A a b) = A a b

namespace LocalMat
variable {v : InfinitePlace F} {A B : Matrix i j ℂ}

lemma ofReal (M : Matrix i j ℝ) : LocalMat v (M.map Complex.ofReal) := by
  intro _ a b; exact Complex.conj_ofReal _

lemma embedding (M : Matrix i j F) : LocalMat v (M.map v.embedding) := by
  intro h a b; rw [map_apply, ← InfinitePlace.embedding_of_isReal_apply h, Complex.conj_ofReal]

lemma ofReal_re (h : LocalMat v A) (hv : v.IsReal) (a b) : ((A a b).re : ℂ) = A a b :=
  Complex.conj_eq_iff_re.mp (h hv a b)

lemma zero : LocalMat v (0 : Matrix i j ℂ) := by intro _ a b; simp

lemma one [DecidableEq i] : LocalMat v (1 : Matrix i i ℂ) := by
  intro _ a b; simp only [one_apply]; split <;> simp

lemma neg (hA : LocalMat v A) : LocalMat v (-A) := by
  intro h a b; simp [hA h]

lemma add (hA : LocalMat v A) (hB : LocalMat v B) : LocalMat v (A + B) := by
  intro h a b; simp [hA h, hB h]

lemma sub (hA : LocalMat v A) (hB : LocalMat v B) : LocalMat v (A - B) := by
  rw [sub_eq_add_neg]; exact hA.add hB.neg

lemma smul (hA : LocalMat v A) (t : ℝ) : LocalMat v (t • A) := by
  intro h a b; simp [hA h]

lemma transpose (hA : LocalMat v A) : LocalMat v Aᵀ := fun h _ _ => hA h _ _

lemma submatrix {i' j' : Type} (hA : LocalMat v A) (p : i' → i) (q : j' → j) :
    LocalMat v (A.submatrix p q) := fun h _ _ => hA h _ _

lemma conjTranspose (hA : LocalMat v A) : LocalMat v Aᴴ := by
  intro h a b; simp [hA h]

lemma iff_conjTranspose : LocalMat v A ↔ (v.IsReal → Aᴴ = Aᵀ) :=
  ⟨fun hA h => Matrix.ext fun _ _ => hA h _ _,
   fun hA h a b => congrArg (fun M : Matrix j i ℂ => M b a) (hA h)⟩

lemma mul [Fintype j] {C : Matrix j k ℂ}
    (hA : LocalMat v A) (hC : LocalMat v C) : LocalMat v (A * C) := by
  intro h a b; simp [mul_apply, hA h, hC h]

variable [Fintype i] [DecidableEq i] {M : Matrix i i ℂ}

lemma inv (hM : LocalMat v M) : LocalMat v M⁻¹ :=
  iff_conjTranspose.mpr fun h => by
    rw [conjTranspose_nonsing_inv, transpose_nonsing_inv, iff_conjTranspose.mp hM h]

lemma det (hM : LocalMat v M) (h : v.IsReal) : conj M.det = M.det := by
  simpa using congrArg Matrix.det (iff_conjTranspose.mp hM h)

end LocalMat

/-! ## Archimedean changes of frame -/

section
variable (F i) [Fintype i] [DecidableEq i]

def archGLSubgroup : Subgroup (InfinitePlace F → GL i ℂ) where
  carrier := {g | ∀ v, LocalMat v (g v).val}
  one_mem' _ := .one
  mul_mem' := fun h k v => (h v).mul (k v)
  inv_mem' := fun h v => by rw [Pi.inv_apply, GeneralLinearGroup.coe_inv]; exact (h v).inv

abbrev ArchGL := ↥(archGLSubgroup F i)

variable {F i}

namespace ArchGL

def mat (g : ArchGL F i) (v : InfinitePlace F) : Matrix i i ℂ := (g.val v).val

theorem localMat (g : ArchGL F i) (v : InfinitePlace F) : LocalMat v (g.mat v) :=
  g.property v

theorem isUnit_mat (g : ArchGL F i) (v : InfinitePlace F) : IsUnit (g.mat v) :=
  (g.val v).isUnit

theorem ext {g h : ArchGL F i} (he : ∀ v, g.mat v = h.mat v) : g = h :=
  Subtype.ext <| funext fun v => Units.ext (he v)

@[simp] theorem mat_one (v : InfinitePlace F) : mat (1 : ArchGL F i) v = 1 := rfl

@[simp] theorem mat_mul (g h : ArchGL F i) (v) :
    mat (g * h) v = g.mat v * h.mat v := rfl

theorem mat_inv (g : ArchGL F i) (v) :
    mat g⁻¹ v = (g.mat v)⁻¹ := GeneralLinearGroup.coe_inv _

def ofMat (A : InfinitePlace F → Matrix i i ℂ)
    (hl : ∀ v, LocalMat v (A v)) (hu : ∀ v, IsUnit (A v)) : ArchGL F i :=
  ⟨fun v => (hu v).unit, hl⟩

@[simp] theorem mat_ofMat (A : InfinitePlace F → Matrix i i ℂ) (hl hu v) :
    (ofMat A hl hu).mat v = A v := rfl

end ArchGL

/-- Diagonal embedding. -/
def archGL : GL i F →* ArchGL F i where
  toFun g := ⟨fun v => GeneralLinearGroup.map v.embedding g, fun _ => LocalMat.embedding _⟩
  map_one' := Subtype.ext <| funext fun _ => map_one _
  map_mul' _ _ := Subtype.ext <| funext fun _ => map_mul _ _ _

@[simp] theorem mat_archGL (g : GL i F) (v) :
    (archGL g).mat v = g.val.map v.embedding := rfl

end

/-! ## Positive metrics -/

structure Cone (F : Type) [Field F] (i : Type) where
  mat : InfinitePlace F → Matrix i i ℂ
  localMat (v) : LocalMat v (mat v)
  posDef (v) : (mat v).PosDef

namespace Cone

@[ext (iff := false)] theorem ext {m m' : Cone F i}
    (h : ∀ v, m.mat v = m'.mat v) : m = m' := by
  have := funext h
  cases m; cases m'; cases this; rfl

instance [DecidableEq i] : One (Cone F i) := ⟨⟨fun _ => 1, fun _ => .one, fun _ => .one⟩⟩

@[simp] theorem mat_one [DecidableEq i] (v : InfinitePlace F) :
    (1 : Cone F i).mat v = 1 := rfl

section pull
variable [Fintype i] [Fintype j]

/-- Pull back by an injection. -/
def pull (m : Cone F i) (A : InfinitePlace F → Matrix i j ℂ)
    (hl : ∀ v, LocalMat v (A v)) (hi : ∀ v, Function.Injective (A v).mulVec) : Cone F j where
  mat v := (A v)ᴴ * m.mat v * A v
  localMat v := ((hl v).conjTranspose.mul (m.localMat v)).mul (hl v)
  posDef v := (m.posDef v).conjTranspose_mul_mul_same (hi v)

theorem mat_pull (m : Cone F i) (A : InfinitePlace F → Matrix i j ℂ) (hl hi v) :
    (m.pull A hl hi).mat v = (A v)ᴴ * m.mat v * A v := rfl

variable [DecidableEq i]

instance : SMul (ArchGL F i) (Cone F i) :=
  ⟨fun g m => m.pull g⁻¹.mat g⁻¹.localMat fun v =>
    mulVec_injective_of_isUnit (g⁻¹.isUnit_mat v)⟩

theorem mat_smul_arch (g : ArchGL F i) (m : Cone F i) (v) :
    (g • m).mat v = (g⁻¹.mat v)ᴴ * m.mat v * g⁻¹.mat v := rfl

instance : MulAction (ArchGL F i) (Cone F i) where
  one_smul m := ext fun v => by simp [mat_smul_arch]
  mul_smul g h m := ext fun v => by simp [mat_smul_arch, Matrix.mul_assoc]

instance : MulAction (GL i F) (Cone F i) :=
  MulAction.compHom _ archGL

theorem smul_def (g : GL i F) (m : Cone F i) : g • m = archGL g • m := rfl

theorem mat_smul (g : GL i F) (m : Cone F i) (v) :
    (g • m).mat v =
      (g⁻¹.val.map v.embedding)ᴴ * m.mat v * (g⁻¹.val.map v.embedding) := by
  rw [smul_def, mat_smul_arch, ← map_inv, mat_archGL]

end pull

instance : TopologicalSpace (Cone F i) := .induced mat inferInstance
instance : MeasurableSpace (Cone F i) := borel _
instance : BorelSpace (Cone F i) := ⟨rfl⟩

open Topology

theorem embedding_mat : IsEmbedding (mat (F := F) (i := i)) :=
  ⟨⟨rfl⟩, fun _ _ h => ext (congrFun h)⟩

instance : T2Space (Cone F i) := embedding_mat.t2Space

instance [NumberField F] [Finite i] : SecondCountableTopology (Cone F i) :=
  have : SecondCountableTopology (Matrix i i ℂ) :=
    inferInstanceAs (SecondCountableTopology (i → i → ℂ))
  embedding_mat.isInducing.secondCountableTopology

end Cone

/-! ## Plot structure and smoothness -/

section
variable {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {r : Reg}

/-- Coordinate plot structure on complex matrices. -/
scoped instance : Plots (Matrix i j ℂ) := inferInstanceAs (Plots (i → j → ℂ))

lemma regAt_matrix [Finite i] [Finite j] {A : X → Matrix i j ℂ} :
    RegAt r A x ↔ ∀ a b, RegAt r (fun y => A y a b) x := by
  change RegAt r (fun y a b => A y a b) x ↔ _
  simp_rw [regAt_pi]

variable [Finite i] [Finite j]

lemma regAt_matrix_mul [Fintype k]
    {A : X → Matrix i k ℂ} {B : X → Matrix k j ℂ}
    (hA : RegAt r A x) (hB : RegAt r B x) :
    RegAt r (fun y => A y * B y) x :=
  regAt_matrix.mpr fun a b => by
    simp only [mul_apply]
    exact RegAt.sum fun _ _ => (regAt_matrix.mp hA _ _).mul (regAt_matrix.mp hB _ _)

lemma regAt_matrix_add
    {A B : X → Matrix i j ℂ}
    (hA : RegAt r A x) (hB : RegAt r B x) :
    RegAt r (fun y => A y + B y) x :=
  regAt_matrix.mpr fun _ _ => (regAt_matrix.mp hA _ _).add (regAt_matrix.mp hB _ _)

lemma regAt_matrix_sub
    {A B : X → Matrix i j ℂ}
    (hA : RegAt r A x) (hB : RegAt r B x) :
    RegAt r (fun y => A y - B y) x :=
  regAt_matrix.mpr fun _ _ => (regAt_matrix.mp hA _ _).sub (regAt_matrix.mp hB _ _)

lemma smoothAt_conjTranspose {A : X → Matrix i j ℂ} (hA : SmoothAt A x) :
    SmoothAt (fun y => (A y)ᴴ) x :=
  regAt_matrix.mpr fun _ _ => (regAt_matrix.mp hA _ _).conj

variable [Fintype k] [DecidableEq k] {M : X → Matrix k k ℂ}

lemma regAt_matrix_det (hM : RegAt r M x) : RegAt r (fun y => (M y).det) x := by
  simp only [det_apply']
  exact RegAt.sum fun _ _ =>
    regAt_const.mul (RegAt.prod fun _ _ => regAt_matrix.mp hM _ _)

lemma regAt_matrix_inv (hM : RegAt r M x) (hx : IsUnit (M x)) :
    RegAt r (fun y => (M y)⁻¹) x := by
  refine regAt_matrix.mpr fun a b => ?_
  simp only [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((regAt_matrix_det hM).inv ((isUnit_iff_isUnit_det _).mp hx).ne_zero).mul
    (regAt_matrix_det (regAt_matrix.mpr fun a' b' => ?_))
  simp only [updateRow_apply]
  split
  · exact regAt_const
  · exact regAt_matrix.mp hM _ _

end

namespace Cone

instance : Plots (Cone F i) := Plots.induced mat

variable [NumberField F] {X : Type*} [TopologicalSpace X] [Plots X] {x : X}
    {m : X → Cone F i} {r : Reg}

theorem regAt_iff :
    RegAt r m x ↔ ∀ v, RegAt r (fun y => (m y).mat v) x :=
  (regAt_induced_iff mat embedding_mat.isInducing).trans regAt_pi

theorem regAt_mat (m : Cone F i) (v) :
    RegAt r (fun w : Cone F i => w.mat v) m :=
  regAt_iff.mp regAt_id _

variable [Fintype i] [Fintype j]

theorem smoothAt_pull {A : X → InfinitePlace F → Matrix i j ℂ}
    (hm : SmoothAt m x) (hA : ∀ v, SmoothAt (fun y => A y v) x)
    (hl : ∀ y v, LocalMat v (A y v))
    (hi : ∀ y v, Function.Injective (A y v).mulVec) :
    SmoothAt (fun y => (m y).pull (A y) (hl y) (hi y)) x :=
  regAt_iff.mpr fun v =>
    regAt_matrix_mul (regAt_matrix_mul (smoothAt_conjTranspose (hA v))
      (regAt_iff.mp hm v)) (hA v)

variable [DecidableEq i]

theorem smoothAt_smul_arch (g : ArchGL F i) (hm : SmoothAt m x) :
    SmoothAt (fun y => g • m y) x :=
  smoothAt_pull (A := fun _ => g⁻¹.mat) hm (fun _ => regAt_const)
    (fun _ => g⁻¹.localMat) (fun _ v => mulVec_injective_of_isUnit (g⁻¹.isUnit_mat v))

theorem smoothAt_smul (g : GL i F) (hm : SmoothAt m x) :
    SmoothAt (fun y => g • m y) x :=
  smoothAt_smul_arch (archGL g) hm

instance : ContinuousConstSMul (ArchGL F i) (Cone F i) where
  continuous_const_smul g := continuous_iff_continuousAt.mpr fun _ =>
    (smoothAt_smul_arch g regAt_id).continuousAt

instance : ContinuousConstSMul (GL i F) (Cone F i) where
  continuous_const_smul g := continuous_const_smul (archGL g)

end Cone

end OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
