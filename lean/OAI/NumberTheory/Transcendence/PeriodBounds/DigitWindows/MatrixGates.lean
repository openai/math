module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RegionOp
public import OAI.NumberTheory.Transcendence.Torsion.QZ
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import Mathlib.LinearAlgebra.Matrix.Module

/-!
# Matrix gates on words

Syntax for equal-width columns. Both wires and labels will use this type. For
example, `copZ K M` is the action of the integral matrix `M` on doubled wires in region
`K`. The corresponding label map is `copZ K Mᵀ`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
namespace DigitWindows

open OAI.NumberTheory.Transcendence.Groups Equiv
open scoped Matrix Kronecker

section
variable {I J H R S A : Type*}

/-- Diagonal doubling (same action on both copies). -/
def dbl [Semiring R] (M : Matrix J I R) : Matrix (J × Bool) (I × Bool) R :=
  M ⊗ₖ (1 : Matrix Bool Bool R)

lemma dbl_apply [Semiring R] (M : Matrix J I R) (j i b c) :
    dbl M (j,b) (i,c) = if b = c then M j i else 0 := by
  simp [dbl, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma map_dbl [Semiring R] [Semiring S] (M : Matrix J I R) (f : R →+* S) :
    (dbl M).map f = dbl (M.map f) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp only [Matrix.map_apply, dbl_apply, apply_ite f, map_zero]

lemma transpose_dbl [Semiring R] (M : Matrix J I R) :
    (dbl M)ᵀ = dbl Mᵀ := by
  ext ⟨_, _⟩ ⟨_, _⟩
  simp [dbl_apply, eq_comm]

lemma dbl_one [Semiring R] [DecidableEq I] : dbl (1 : Matrix I I R) = 1 :=
  Matrix.one_kronecker_one

lemma dbl_mul [CommSemiring R] [Fintype J] (M : Matrix H J R) (N : Matrix J I R) :
    dbl (M * N) = dbl M * dbl N := by
  rw [dbl, dbl, dbl, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

lemma mv_dbl [Semiring R] [AddCommMonoid A] [Module R A] [Fintype I]
    (M : Matrix J I R) (x : I × Bool → A) (j b) :
    mv (dbl M) x (j,b) = mv M (fun i => x (i,b)) j := by
  simp [mv_apply, Fintype.sum_prod_type, dbl_apply, ite_smul]

end

section
/-! ### Contragredient action -/
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
  (A : Type*) [AddCommGroup A] [Module R A]

open scoped Matrix.Module in
/-- Contragredient action on labels `I → A`, bundled as permutations. -/
def contra : GL I R →* Perm (I → A) :=
  (MulAction.toPermHom _ _).comp glDual

def dblGL : GL I R →* GL (I × Bool) R :=
  glTens.comp ((MonoidHom.id _).prod 1)

lemma dblGL_val (g : GL I R) : (dblGL g).val = dbl g.val := rfl

/-- Contragredient action on doubled labels (see also `ccontraAdd`). -/
def ccontra : GL I R →* Perm (I × Bool → A) :=
  (contra A).comp dblGL

variable {A}

lemma contra_eq (g : GL I R) (x : I → A) :
    contra A g x = mv (g⁻¹).valᵀ x := rfl

lemma ccontra_eq (g : GL I R) (x : I × Bool → A) :
    ccontra A g x = mv (dbl (g⁻¹).valᵀ) x := by
  rw [ccontra, MonoidHom.comp_apply, contra_eq, ← map_inv, dblGL_val, transpose_dbl]

lemma ccontra_apply (g : GL I R) (x : I × Bool → A) (i b) :
    ccontra A g x (i,b) = ∑ j, (g⁻¹).val j i • x (j,b) := by
  rw [ccontra_eq, mv_dbl]
  rfl

variable (A)

/-- Same action as `contra`, bundled as an additive equivalence. -/
def contraAdd (g : GL I R) : (I → A) ≃+ (I → A) where
  __ := contra A g
  map_add' := mv_add _

/-- Same action as `ccontra`, bundled as an additive equivalence. -/
def ccontraAdd (g : GL I R) : (I × Bool → A) ≃+ (I × Bool → A) :=
  contraAdd A (dblGL g)

lemma contraAdd_apply (g : GL I R) (x) : contraAdd A g x = contra A g x := rfl
lemma ccontraAdd_apply (g : GL I R) (x) : ccontraAdd A g x = ccontra A g x := rfl

variable {A} {S : Type*} [CommRing S] [Module S A]

lemma ccontra_map (f : R →+* S) (hf : ∀ r (x : A), (f r) • x = r • x) (g : GL I R) :
    ccontra A (Matrix.GeneralLinearGroup.map f g) = ccontra A g := by
  apply Equiv.ext
  intro x
  rw [ccontra_eq, ccontra_eq, ← map_inv]
  change mv (dbl ((g⁻¹).valᵀ.map f)) x = _
  rw [← map_dbl]
  exact mv_map _ _ hf _

end

/-! ### Columns -/
variable [Digit] {I J : Type}

abbrev Columns (I : Type) (K : Region) := I → Word K

/-- Complex column. Coordinate convention: false real, true imaginary. -/
abbrev CTag (I : Type) (K : Region) := Columns (I × Bool) K

/-- Matrix reduced to a word. -/
def dropZ (K : Region) (M : Matrix J I ℤ) : Matrix J I (Word K) :=
  M.map (Int.castRingHom _)

/-- Matrix reduced to a word. -/
def dropP (K : Region) (M : Matrix J I (PadicInt Digit.val)) : Matrix J I (Word K) :=
  M.map (PadicInt.toZModPow K.len)

section
variable [Finite I]

def op {K : Region} (M : Matrix J I (Word K)) : Columns I K →+ Columns J K :=
  letI := Fintype.ofFinite I
  mvAdd M

def cop {K : Region} (M : Matrix J I (Word K)) : CTag I K →+ CTag J K :=
  op (dbl M)

def opZ (K : Region) (M : Matrix J I ℤ) : Columns I K →+ Columns J K :=
  letI := Fintype.ofFinite I
  Region.op K M

def copZ (K : Region) (M : Matrix J I ℤ) : CTag I K →+ CTag J K :=
  opZ K (dbl M)

def opP (K : Region) (M : Matrix J I (PadicInt Digit.val)) :
    Columns I K →+ Columns J K :=
  op (dropP K M)

def copP (K : Region) (M : Matrix J I (PadicInt Digit.val)) :
    CTag I K →+ CTag J K :=
  opP K (dbl M)

end

section
variable [Finite I]

lemma opZ_eq (K : Region) (M : Matrix J I ℤ) : opZ K M = op (dropZ K M) := rfl

lemma copZ_eq (K : Region) (M : Matrix J I ℤ) : copZ K M = cop (dropZ K M) := by
  rw [copZ, opZ_eq, cop, dropZ, map_dbl]
  rfl

lemma opP_eq (K : Region) (M : Matrix J I (PadicInt Digit.val)) :
    opP K M = op (dropP K M) := rfl

lemma copP_eq (K : Region) (M : Matrix J I (PadicInt Digit.val)) :
    copP K M = cop (dropP K M) := by
  rw [copP, opP_eq, cop, dropP, map_dbl]
  rfl

omit [Finite I] in
lemma dropP_int (K : Region) (M : Matrix J I ℤ) :
    dropP K (M.map (Int.castRingHom _)) = dropZ K M :=
  Matrix.ext fun j i => map_intCast (PadicInt.toZModPow (p := Digit.val) K.len) (M j i)

lemma opP_int (K : Region) (M : Matrix J I ℤ) :
    opP K (M.map (Int.castRingHom _)) = opZ K M := by
  rw [opP_eq, dropP_int, opZ_eq]

lemma copP_int (K : Region) (M : Matrix J I ℤ) :
    copP K (M.map (Int.castRingHom _)) = copZ K M := by
  rw [copP_eq, dropP_int, copZ_eq]

end

section
variable [i : Fintype I]

lemma op_apply {K : Region} (M : Matrix J I (Word K)) (x) :
    op M x = M *ᵥ x := by
  rw [Subsingleton.elim i (Fintype.ofFinite I)]
  rfl

lemma opZ_region (K : Region) (M : Matrix J I ℤ) :
    opZ K M = (Region.op K M : Columns I K →+ Columns J K) := by
  rw [Subsingleton.elim i (Fintype.ofFinite I)]
  rfl

lemma opZ_apply (K : Region) (M : Matrix J I ℤ) (x) :
    opZ K M x = mv M x := by
  rw [opZ_eq, op_apply, ← mv_eq_mulVec, dropZ]
  exact mv_intCast _ _

lemma copZ_apply (K : Region) (M : Matrix J I ℤ) (x) :
    copZ K M x = mv (dbl M) x :=
  opZ_apply ..

variable [DecidableEq I]

lemma ccontra_cop {K : Region} (g : GL I (Word K)) (x) :
    ccontra (Word K) g x = cop (g⁻¹).valᵀ x := by
  rw [ccontra_eq, cop, op_apply, mv_eq_mulVec]

lemma ccontra_copZ (K : Region) (g : GL I ℤ) (x) :
    ccontra (Word K) g x = copZ K (g⁻¹).valᵀ x := by
  rw [ccontra_eq, copZ_apply]

end

/-! ### Action at a finite level divisible by the band level -/

section
open Matrix (GeneralLinearGroup)

/-- Contragredient action on region `K` from a higher level `N`. -/
def regionAction (K : Region) (W : Type) [Fintype W] [DecidableEq W]
    {N : ℕ} (h : Digit.val ^ K.len ∣ N) : GL W (ZMod N) →* Perm (CTag W K) :=
  (ccontra (Word K)).comp (GeneralLinearGroup.map (ZMod.castHom h (Word K)))

variable (K : Region) [Fintype I] [DecidableEq I]
  {N N' : ℕ} (h : Digit.val ^ K.len ∣ N)

lemma regionAction_eq [Module (ZMod N) (Word K)] :
    regionAction K I h = ccontra (Word K) := by
  refine MonoidHom.ext fun g => ccontra_map (ZMod.castHom h (Word K)) ?_ g
  intro r x
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective r
  rw [map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

lemma regionAction_map (hd : N ∣ N') (g : GL I (ZMod N')) :
    regionAction K I h (GeneralLinearGroup.map (ZMod.castHom hd (ZMod N)) g) =
      regionAction K I (dvd_trans h hd) g := by
  rw [regionAction, MonoidHom.comp_apply, regionAction, MonoidHom.comp_apply,
    ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, ZMod.castHom_comp]

end

end DigitWindows
end OAI.NumberTheory.Transcendence.PeriodBounds
