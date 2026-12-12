import OAI.RepresentationTheory.Algebraic.ReductiveProducts
import OAI.RepresentationTheory.Graded.MatrixCoefficients

/-!
Scalar intertwiners act on equivariant matrices from both sides. Reynolds averaging respects these
actions and their pairings.
-/

/-! ## Matrix bimodules -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {M : I → I → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]

/-- Sufficient generation condition for the index set. -/
def MatrixKernel.SpansCoordinates (X : I → MatrixModule O) : Prop :=
  O.toSubmodule ≤ Submodule.span ℂ
    {f | ∃ i a b, (fun g => (X i).m g a b) = f}

/-- Scalar matrix category on the indices. -/
abbrev MatrixKernel.ScalarIntertwiner (X : I → MatrixModule O) (i j : I) : Type :=
  (X i).scalar (X j)

def MatrixKernel.identityMatrix (X : I → MatrixModule O) (i : I) : ScalarIntertwiner X i i :=
  ⟨1, (MatrixModule.mem_scalar ..).mpr (by simp)⟩

theorem MatrixKernel.identityMatrix_val (X : I → MatrixModule O) (i : I)
    [DecidableEq (X i).indices] :
    (identityMatrix X i).val = 1 := Matrix.ext fun _ _ => by simp [identityMatrix,Matrix.one_apply]

def MatrixKernel.compose (f : ScalarIntertwiner X j k) (g : ScalarIntertwiner X i j) :
    ScalarIntertwiner X i k :=
  ⟨f.val * g.val, (MatrixModule.mem_scalar ..).mpr fun x => by
    rw [Matrix.mul_assoc, (MatrixModule.mem_scalar ..).mp g.2 x, ← Matrix.mul_assoc,
      (MatrixModule.mem_scalar ..).mp f.2 x, Matrix.mul_assoc]⟩

structure MatrixKernel.ScalarBimodule (X : I → MatrixModule O) (M : I → I → Type)
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)] where
  left {i j k : I} : ScalarIntertwiner X j k →ₗ[ℂ] M i j →ₗ[ℂ] M i k
  right {i j k : I} : ScalarIntertwiner X i j →ₗ[ℂ] M j k →ₗ[ℂ] M i k
  left_identityMatrix {i j : I} (m : M i j) : left (identityMatrix X j) m = m
  right_identityMatrix {i j : I} (m : M i j) : right (identityMatrix X i) m = m
  left_compose {i j k l : I} (f : ScalarIntertwiner X k l) (g : ScalarIntertwiner X j k) (m : M i j) :
    left (compose f g) m = left f (left g m)
  right_compose {i j k l : I} (f : ScalarIntertwiner X j k) (g : ScalarIntertwiner X i j) (m : M k l) :
    right (compose f g) m = right g (right f m)
  left_right {i j k l : I} (f : ScalarIntertwiner X k l) (g : ScalarIntertwiner X i j) (m : M j k) :
    left f (right g m) = right g (left f m)

/-- Vector-space-valued matrix cocone. -/
structure MatrixKernel.ScalarBimodule.Natural (m : ScalarBimodule X M)
    (F : ∀ i j, M i j →ₗ[ℂ] (X i).mats (X j) W) : Prop where
  left {i j k : I} (f : ScalarIntertwiner X j k) (a : M i j) :
    F i k (m.left f a) = Entry.left f.val (F i j a)
  right {i j k : I} (f : ScalarIntertwiner X i j) (a : M j k) :
    F i k (m.right f a) = Entry.right f.val (F j k a)

abbrev MatrixModule.restrictAlong (Y : MatrixModule O) (p : H →* G) (hp : IsRegular P O p) :
    MatrixModule P where
  indices := Y.indices
  matrixRep := {
    m := fun h => Y.m (p h)
    one' := by simp
    mul := by intros; rw [map_mul,Y.mul]
    regular := fun i j => hp (Y.matrixRep.regular i j)
  }

/-- Pull along the first projection. -/
abbrev MatrixModule.fst (Y : MatrixModule O) : MatrixModule (O.prod O) :=
  Y.restrictAlong (MonoidHom.fst ..) IsRegular.fst

/-- Pull along the second projection. -/
abbrev MatrixModule.snd (Y : MatrixModule O) : MatrixModule (O.prod O) :=
  Y.restrictAlong (MonoidHom.snd ..) IsRegular.snd

abbrev MatrixKernel.equivariantMatrices (X : I → MatrixModule O) (ρ : RationalRep (O.prod O) V)
    (i j : I) :
    Submodule ℂ ((X i).mats (X j) V) :=
  (X i).snd.hom (X j).fst ρ

structure MatrixKernel.Realization (m : ScalarBimodule X M) (ρ : RationalRep (O.prod O) V) where
  matrix (i j : I) : M i j →ₗ[ℂ] (X i).mats (X j) V
  natural : m.Natural matrix
  mem {i j : I} (a : M i j) : matrix i j a ∈ equivariantMatrices X ρ i j
  injective (i j : I) : Function.Injective (matrix i j)
  onto {i j : I} {A : (X i).mats (X j) V} :
    A ∈ equivariantMatrices X ρ i j → ∃ a, matrix i j a = A

structure MatrixKernel.ScalarBimodule.RespectsComplex (m : ScalarBimodule X M)
    (C : ∀ i j, Complex ℂ (M i j)) :
    Prop where
  left {i j k : I} (f : ScalarIntertwiner X j k) : ChainCompatible (C i j) (C i k) (m.left f)
  right {i j k : I} (f : ScalarIntertwiner X i j) : ChainCompatible (C j k) (C i k) (m.right f)

namespace MatrixKernel.Realization

variable {m : ScalarBimodule X M} {ρ : RationalRep (O.prod O) V} (r : Realization m ρ)

abbrev RespectsComplex (C : ∀ i j, Complex ℂ (M i j)) (D : Complex ℂ V) : Prop :=
  ∀ i j, ChainCompatible (C i j) (Entry.cx _ _ D) (r.matrix i j)

theorem matrix_left (f : ScalarIntertwiner X j k) (a : M i j) :
    r.matrix i k (m.left f a) = Entry.left f.val (r.matrix i j a) :=
  r.natural.left f a

theorem matrix_right (f : ScalarIntertwiner X i j) (a : M j k) :
    r.matrix i k (m.right f a) = Entry.right f.val (r.matrix j k a) :=
  r.natural.right f a

def matrixEquiv (i j : I) : M i j ≃ₗ[ℂ] equivariantMatrices X ρ i j :=
  LinearEquiv.ofBijective ((r.matrix i j).codRestrict _ r.mem)
    ⟨fun _ _ h => r.injective i j (congrArg Subtype.val h), fun A =>
      let ⟨a, h⟩ := r.onto A.2
      ⟨a, Subtype.ext h⟩⟩

@[simp] theorem matrix_equiv_symm (A : equivariantMatrices X ρ i j) :
    r.matrix i j ((r.matrixEquiv i j).symm A) = A.val :=
  congrArg Subtype.val ((r.matrixEquiv i j).apply_symm_apply A)

end MatrixKernel.Realization

theorem MatrixKernel.mem_hom :
    ∀ {S T : MatrixModule O} {ρ : RationalRep O V} {A : S.mats T V},
    A ∈ S.hom T ρ ↔
      ∀ g, Entry.map (ρ g) A = Entry.left (T.m g⁻¹) (Entry.right (S.m g) A) := by
  intro S T ρ A
  rw [S.mem_hom]
  refine forall_congr' fun g => ?_
  constructor
  · intro h
    rw [h, ← Entry.left_mul, T.inv_mul, Entry.left_one]
  · intro h
    rw [h, ← Entry.left_mul, T.mul_inv, Entry.left_one]

theorem MatrixKernel.Realization.matrix_equivariant {m : ScalarBimodule X M}
    {ρ : RationalRep (O.prod O) V} (r : Realization m ρ)
    (g : G × G) (a : M i j) :
    Entry.map (ρ g) (r.matrix i j a) =
    Entry.left ((X j).m g.1⁻¹) (Entry.right ((X i).m g.2) (r.matrix i j a)) :=
  mem_hom.mp (r.mem a) g

section

variable {S T Z : MatrixModule O} {ρ : RationalRep O V}

theorem MatrixKernel.left_mem {f : T.mats Z ℂ} (hf : f ∈ T.scalar Z)
    {A : S.mats T V} (hA : A ∈ S.hom T ρ) : Entry.left f A ∈ S.hom Z ρ := by
  rw [S.mem_hom]
  intro g
  rw [← Entry.left_right, Entry.map_left, (S.mem_hom ..).mp hA g,
    ← Entry.left_mul, ← Entry.left_mul, (T.mem_scalar ..).mp hf g]

theorem MatrixKernel.right_mem {f : S.mats T ℂ} (hf : f ∈ S.scalar T)
    {A : T.mats Z V} (hA : A ∈ T.hom Z ρ) : Entry.right f A ∈ S.hom Z ρ := by
  rw [S.mem_hom]
  intro g
  rw [Entry.map_right, Entry.left_right, ← (T.mem_hom ..).mp hA g,
    ← Entry.right_mul, ← Entry.right_mul, (S.mem_scalar ..).mp hf g]

def MatrixKernel.pullbackScalar (p : H →* G) (hp : IsRegular P O p) (f : S.scalar T) :
    (S.restrictAlong p hp).scalar (T.restrictAlong p hp) :=
  ⟨f.val, (MatrixModule.mem_scalar ..).mpr fun h => (MatrixModule.mem_scalar ..).mp f.2 (p h)⟩

end

structure MatrixKernel.StableUnderComposition (X : I → MatrixModule O)
    (D : ∀ i j, Submodule ℂ ((X i).mats (X j) V)) : Prop where
  left {i j k : I} (f : ScalarIntertwiner X j k) (a : D i j) :
    Entry.left f.val a.val ∈ D i k
  right {i j k : I} (f : ScalarIntertwiner X i j) (a : D j k) :
    Entry.right f.val a.val ∈ D i k

namespace MatrixKernel.StableUnderComposition

variable {D : ∀ i j, Submodule ℂ ((X i).mats (X j) V)} (h : StableUnderComposition X D)

include h in
def scalarBimodule : ScalarBimodule X (fun i j => D i j) where
  left := restrictPair Entry.left (fun _ hf _ ha => h.left ⟨_, hf⟩ ⟨_, ha⟩)
  right := restrictPair Entry.right (fun _ hf _ ha => h.right ⟨_, hf⟩ ⟨_, ha⟩)
  left_identityMatrix a := Subtype.ext (Entry.left_one a.val)
  right_identityMatrix a := Subtype.ext (Entry.right_one a.val)
  left_compose f g a := Subtype.ext (Entry.left_mul f.val g.val a.val)
  right_compose f g a := Subtype.ext (Entry.right_mul f.val g.val a.val)
  left_right f g a := Subtype.ext (Entry.left_right f.val g.val a.val)

theorem natural : h.scalarBimodule.Natural (fun i j => (D i j).subtype) where
  left _ _ := rfl
  right _ _ := rfl

end MatrixKernel.StableUnderComposition

abbrev MatrixKernel.diagonalMatrices (X : I → MatrixModule O) (α : RationalRep O U) (i j : I) :
    Submodule ℂ ((X i).mats (X j) U) := (X i).hom (X j) α

theorem MatrixKernel.stableUnderComposition_diagonal (X : I → MatrixModule O)
    (α : RationalRep O U) :
    StableUnderComposition X (diagonalMatrices X α) where
  left f a := left_mem f.2 a.2
  right f a := right_mem f.2 a.2

theorem MatrixKernel.stableUnderComposition (X : I → MatrixModule O)
    (ρ : RationalRep (O.prod O) V) :
    StableUnderComposition X (equivariantMatrices X ρ) where
  left {i j k} f a := by
    have hf : f.val ∈ (X j).fst.scalar (X k).fst :=
      (MatrixModule.mem_scalar ..).mpr fun g => (MatrixModule.mem_scalar ..).mp f.2 g.1
    exact left_mem (S := (X i).snd) (ρ := ρ) hf a.2
  right {i j k} f a := by
    have hf : f.val ∈ (X i).snd.scalar (X j).snd :=
      (MatrixModule.mem_scalar ..).mpr fun g => (MatrixModule.mem_scalar ..).mp f.2 g.2
    exact right_mem (Z := (X k).fst) (ρ := ρ) hf a.2

def MatrixKernel.diagonal (X : I → MatrixModule O) (α : RationalRep O U) :
    ScalarBimodule X (fun i j => diagonalMatrices X α i j) :=
      (stableUnderComposition_diagonal X α).scalarBimodule

def MatrixKernel.canonicalBimodule (X : I → MatrixModule O) (ρ : RationalRep (O.prod O) V) :
    ScalarBimodule X (fun i j => equivariantMatrices X ρ i j) :=
      (stableUnderComposition X ρ).scalarBimodule

def MatrixKernel.canonicalRealization (X : I → MatrixModule O) (ρ : RationalRep (O.prod O) V) :
    Realization (canonicalBimodule X ρ) ρ where
  matrix i j := (equivariantMatrices X ρ i j).subtype
  natural := (stableUnderComposition X ρ).natural
  mem a := a.2
  injective _ _ := Subtype.val_injective
  onto h := ⟨⟨_, h⟩, rfl⟩

theorem MatrixKernel.canonicalRealization_apply {ρ : RationalRep (O.prod O) V}
    (a : equivariantMatrices X ρ i j) :
    (canonicalRealization X ρ).matrix i j a = a.val := rfl

/-- Coefficient spanning for any matrix-valued family. -/
def MatrixKernel.EntriesSpan (X : I → MatrixModule O) (F : ∀ i j, M i j →ₗ[ℂ] (X i).mats (X j) V) :
    Prop :=
  Submodule.span ℂ {v | ∃ i j a s t, F i j a s t = v} = ⊤

namespace MatrixKernel.EntriesSpan

variable {F : ∀ i j, M i j →ₗ[ℂ] (X i).mats (X j) V} (h : EntriesSpan X F)
include h

@[elab_as_elim] theorem induction {p : V → Prop} (v : V)
    (entry : ∀ i j a s t, p (F i j a s t)) (zero : p 0)
    (add : ∀ v w, p v → p w → p (v + w)) : p v := by
  suffices ∀ z : ℂ, p (z • v) by simpa using this 1
  have hv : v ∈ Submodule.span ℂ {v | ∃ i j a s t, F i j a s t = v} := h ▸ trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, a, s, t, rfl⟩ := hx
    intro z; simpa using entry i j (z • a) s t
  | zero => simpa
  | add x y _ _ hx hy =>
    intro z; simpa only [smul_add] using add _ _ (hx z) (hy z)
  | smul a x _ hx =>
    intro z; rw [smul_smul]; exact hx _

theorem ext {f g : V →ₗ[ℂ] W} (he : ∀ i j a, Entry.map f (F i j a) = Entry.map g (F i j a)) :
    f = g := by
  apply LinearMap.ext
  intro v
  induction v using h.induction with
  | entry i j a s t => exact congrArg (fun x => x s t) (he i j a)
  | zero => simp
  | add v w ih ih' => rw [map_add,map_add,ih,ih']

end MatrixKernel.EntriesSpan

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {M : I → I → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]

variable (r : Reductive O) {S T Z : MatrixModule O}
    {α : RationalRep O U} {ρ : RationalRep O V} {σ : RationalRep O W}

def reynolds (r : Reductive O) (S T : MatrixModule O) (ρ : RationalRep O V) :
    S.mats T V →ₗ[ℂ] S.mats T V :=
  (S.act T r.toRegularGroup ρ).project r.mean

abbrev scalarReynolds (r : Reductive O) (S T : MatrixModule O) :
    S.mats T ℂ →ₗ[ℂ] S.mats T ℂ :=
  reynolds r S T (RationalRep.trivial O ℂ)

theorem reynolds_mem (S T : MatrixModule O) (ρ : RationalRep O V) (A : S.mats T V) :
    reynolds r S T ρ A ∈ S.hom T ρ :=
  r.project_mem (S.act T r.toRegularGroup ρ) A

theorem reynolds_eq {A : S.mats T V} (hA : A ∈ S.hom T ρ) :
    reynolds r S T ρ A = A :=
  r.project_of_mem (S.act T r.toRegularGroup ρ) hA

theorem reynolds_pair_left {b : U →ₗ[ℂ] V →ₗ[ℂ] W}
    (h : MatrixModule.EquiPair α ρ σ b) (A : T.mats Z U)
    {B : S.mats T V} (hB : B ∈ S.hom T ρ) :
    reynolds r S Z σ (Entry.pair b A B) =
    Entry.pair b (reynolds r T Z α A) B := by
  have q : (T.act Z r.toRegularGroup α).Intertwines (S.act Z r.toRegularGroup σ)
      ((Entry.pair b).flip B) := by
    intro g A'
    rw [MatrixModule.act_def, MatrixModule.act_def, LinearMap.flip_apply, LinearMap.flip_apply,
      MatrixModule.conjugateAction_pair S T Z h, hB g]
  exact (q.project r.mean A).symm

theorem reynolds_pair_right {b : U →ₗ[ℂ] V →ₗ[ℂ] W}
    (h : MatrixModule.EquiPair α ρ σ b)
    {A : T.mats Z U} (hA : A ∈ T.hom Z α) (B : S.mats T V) :
    reynolds r S Z σ (Entry.pair b A B) =
    Entry.pair b A (reynolds r S T ρ B) := by

  have q : (S.act T r.toRegularGroup ρ).Intertwines (S.act Z r.toRegularGroup σ)
      (Entry.pair b A) := by
    intro g B'
    rw [MatrixModule.act_def, MatrixModule.act_def, MatrixModule.conjugateAction_pair S T Z h, hA g]
  exact (q.project r.mean B).symm

theorem equivariant_smul (ρ : RationalRep O V) :
    MatrixModule.EquiPair (RationalRep.trivial O ℂ) ρ ρ (LinearMap.lsmul ℂ V) :=
  fun g z v => map_smul (ρ g) z v

theorem equivariant_smul_flip (ρ : RationalRep O V) :
    MatrixModule.EquiPair ρ (RationalRep.trivial O ℂ) ρ (LinearMap.lsmul ℂ V).flip :=
  fun g v z => map_smul (ρ g) z v

theorem reynolds_left (M : T.mats Z ℂ) {A : S.mats T V} (hA : A ∈ S.hom T ρ) :
    reynolds r S Z ρ (Entry.left M A) =
    Entry.left (scalarReynolds r T Z M) A :=
  reynolds_pair_left r (equivariant_smul ρ) M hA

theorem reynolds_right (M : S.mats T ℂ) {A : T.mats Z V} (hA : A ∈ T.hom Z ρ) :
    reynolds r S Z ρ (Entry.right M A) =
    Entry.right (scalarReynolds r S T M) A :=
  reynolds_pair_right r (equivariant_smul_flip ρ) hA M

def scalarProjection (r : Reductive O) (X : I → MatrixModule O) (i j : I) :
    (X i).mats (X j) ℂ →ₗ[ℂ] ScalarIntertwiner X i j :=
  (scalarReynolds r (X i) (X j)).codRestrict _ (reynolds_mem r _ _ _)

theorem scalarProjection_mul_left (A : (X j).mats (X k) ℂ) (f : ScalarIntertwiner X i j) :
    scalarProjection r X i k (A * f.val) = compose (scalarProjection r X j k A) f :=
  Subtype.ext (reynolds_left r A f.2)

theorem scalarProjection_mul_right (f : ScalarIntertwiner X j k) (A : (X i).mats (X j) ℂ) :
    scalarProjection r X i k (f.val * A) = compose f (scalarProjection r X i j A) :=
  Subtype.ext (reynolds_pair_right r (equivariant_smul (RationalRep.trivial O ℂ)) f.2 A)

theorem scalarProjection_one (X : I → MatrixModule O) (i : I) [DecidableEq (X i).indices] :
    scalarProjection r X i i 1 = identityMatrix X i := by
  rw [← identityMatrix_val X i]
  exact Subtype.ext (reynolds_eq r (identityMatrix X i).2)

section single

variable {A B C D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]

omit [Module ℂ V] in
@[elab_as_elim] theorem matrix_induction {p : Matrix A B V → Prop} (M : Matrix A B V)
    (zero : p 0) (add : ∀ M N, p M → p N → p (M + N))
    (single : ∀ a b v, p (Matrix.single a b v)) : p M := by
  rw [Matrix.matrix_eq_sum_single M]
  exact Finset.sum_induction _ p (fun x y => add x y) zero (fun a _ =>
    Finset.sum_induction _ p (fun x y => add x y) zero (fun b _ => single _ _ _))

omit [Fintype A] in
theorem single_mul (a : A) (b : B) (f : Matrix B C ℂ) :
    Matrix.single a b (1 : ℂ) * f =
    ∑ c, f b c • Matrix.single a c (1 : ℂ) := by
  ext a' c'
  by_cases h : a = a' <;>
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, h]

omit [Fintype C] in
theorem mul_single (f : Matrix A B ℂ) (b : B) (c : C) :
    f * Matrix.single b c (1 : ℂ) =
    ∑ a, f a b • Matrix.single a c (1 : ℂ) := by
  ext a' c'
  by_cases h : c = c' <;>
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.single_apply, h]

omit [Fintype A] [Fintype D] in
theorem isolate_entry (a : A) (b : B) (c : C) (d : D) (N : Matrix B C V) :
    Entry.left (Matrix.single a b 1)
      (Entry.right (Matrix.single c d 1) N) =
    Matrix.single a d (N b c) := by
  ext a' d'
  by_cases h : a = a' <;> by_cases g : d = d' <;>
    simp [Entry.left_apply, Entry.right_apply, Matrix.single_apply, h, g]

end single

/-! ## Separating cocones -/

namespace ScalarBimodule

variable (m : ScalarBimodule X M)

def averagedEntries (r : Reductive O) (m : ScalarBimodule X M) {i' j' : I}
    (s' : (X j').indices) (t' : (X i').indices) (i j : I) :
    M i j →ₗ[ℂ] (X i).mats (X j) (M i' j') where
  toFun a := Matrix.of fun s t =>
    m.left (scalarProjection r X j j' (Matrix.single s' s 1))
      (m.right (scalarProjection r X i' i (Matrix.single t t' 1)) a)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem averagedEntries_entry {i' j' : I} (s' : (X j').indices) (t' : (X i').indices)
    (a : M i j) (s t) :
    m.averagedEntries r s' t' i j a s t =
    m.left (scalarProjection r X j j' (Matrix.single s' s 1))
      (m.right (scalarProjection r X i' i (Matrix.single t t' 1)) a) := rfl

theorem averagedEntries_natural {i' j' : I} (s' : (X j').indices) (t' : (X i').indices) :
    m.Natural (m.averagedEntries r s' t') where
  left f a := Matrix.ext fun s t => by
    simp only [Entry.left_apply, averagedEntries_entry]
    rw [← m.left_right f, ← m.left_compose, ← scalarProjection_mul_left, single_mul]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  right f a := Matrix.ext fun s t => by
    simp only [Entry.right_apply, averagedEntries_entry]
    rw [← m.right_compose, ← scalarProjection_mul_right, mul_single]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

theorem sum_averagedEntries (a : M i j) :
    ∑ s, ∑ t, (m.averagedEntries r (i' := i) (j' := j) s t i j a) s t = a := by
  simp only [averagedEntries_entry, ← map_sum, ← LinearMap.sum_apply, Matrix.sum_single_one,
    scalarProjection_one, m.left_identityMatrix, m.right_identityMatrix]

end ScalarBimodule

abbrev leftAction (ρ : RationalRep (O.prod O) V) : RationalRep O V :=
  ρ.along (MonoidHom.inl ..) (IsRegular.id.pair (IsRegular.const 1))

abbrev rightAction (ρ : RationalRep (O.prod O) V) : RationalRep O V :=
  ρ.along (MonoidHom.inr ..) ((IsRegular.const 1).pair IsRegular.id)

abbrev trivialRep (S : MatrixModule O) : MatrixModule O := S.restrictAlong 1 (IsRegular.const 1)

theorem trivialRep_mem (S T : MatrixModule O) (f : S.mats T ℂ) :
    f ∈ (trivialRep S).scalar (trivialRep T) := by
  apply (MatrixModule.mem_scalar ..).mpr
  intro g
  change f * S.m 1 = T.m 1 * f
  simp

def doubleReynolds (S T : MatrixModule O) (ρ : RationalRep (O.prod O) V) :
    S.mats T V →ₗ[ℂ] S.mats T V :=
  reynolds r S (trivialRep T) (rightAction ρ) ∘ₗ reynolds r (trivialRep S) T (leftAction ρ)

variable {β : RationalRep (O.prod O) V}

theorem mem_leftAction {A : S.mats T V} (hA : A ∈ S.snd.hom T.fst β) :
    A ∈ (trivialRep S).hom T (leftAction β) :=
  (MatrixModule.mem_hom ..).mpr fun g => (MatrixModule.mem_hom ..).mp hA (g, 1)

theorem mem_rightAction {A : S.mats T V} (hA : A ∈ S.snd.hom T.fst β) :
    A ∈ S.hom (trivialRep T) (rightAction β) :=
  (MatrixModule.mem_hom ..).mpr fun g => (MatrixModule.mem_hom ..).mp hA (1, g)

theorem doubleReynolds_eq {A : S.mats T V} (hA : A ∈ S.snd.hom T.fst β) :
    doubleReynolds r S T β A = A := by
  rw [doubleReynolds, LinearMap.comp_apply, reynolds_eq r (mem_leftAction hA),
      reynolds_eq r (mem_rightAction hA)]

theorem doubleReynolds_left_right {Y : MatrixModule O} (M : T.mats Z ℂ) (N : Y.mats S ℂ)
    {A : S.mats T V} (hA : A ∈ S.snd.hom T.fst β) :
    doubleReynolds r Y Z β (Entry.left M (Entry.right N A)) =
    Entry.left (scalarReynolds r T Z M) (Entry.right (scalarReynolds r Y S N) A) := by
  rw [doubleReynolds, LinearMap.comp_apply]
  have e : reynolds r (trivialRep Y) Z (leftAction β) (Entry.left M (Entry.right N A)) =
      Entry.left (scalarReynolds r T Z M) (Entry.right N A) :=
    reynolds_left r M (right_mem (trivialRep_mem Y S N) (mem_leftAction hA))
  rw [e, Entry.left_right, Entry.left_right]
  exact reynolds_right r N (left_mem (trivialRep_mem T Z (scalarReynolds r T Z M))
      (mem_rightAction hA))

end MatrixKernel

end

end OAI.RepresentationTheory.Graded
