module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Coords
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# Coordinate connections on series

Syntax for transversality, derivative span and order
(*Arithmetic estimates* §8 L19510–22, 19569–75, 19727–31).
`cov` adapts `OAI.NumberTheory.Transcendence.Schanuel.Osculation.DetectsScalars` (`follow` and lemmas, sign change).
Here inputs are columns, the matrix contributes by left multiplication
and is **added** to entrywise differentiation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

open Module

variable {R : Type} [CommRing R] [Algebra ℚ R]
variable {m n : Type}

/-- Lowers the filtration by at most one. -/
def ModuleFlag.Griff (F : ModuleFlag R n) (D : End ℚ (n → R)) : Prop :=
  ∀ i, ∀ v ∈ F i, D v ∈ F (i-1)

def castA {K : Type} [Field K] (M : Matrix n m K) : Matrix n m K⟦X⟧ :=
  M.map (algebraMap _ _)

variable [Fintype m] [Fintype n]

def cov (D : Derivation ℚ R R) (A : Matrix n n R) : End ℚ (n → R) where
  toFun v := D ∘ v + A *ᵥ v
  map_add' v w := by funext; simp [mulVec_add]; abel
  map_smul' b v := by funext; simp [mulVec_smul, smul_add]

lemma cov_apply (D : Derivation ℚ R R) (A : Matrix n n R) (v) :
    cov D A v = D ∘ v + A *ᵥ v := rfl

lemma cov_smul (D : Derivation ℚ R R) (A : Matrix n n R) (b : R) (v) :
    cov D A (b • v) = b • cov D A v + D b • v := by
  funext; simp [cov_apply, mulVec_smul, D.leibniz]; ring

omit [Fintype n] in
lemma deriv_mulVec (D : Derivation ℚ R R) (M : Matrix n m R) (v) :
    D ∘ (M *ᵥ v) = M *ᵥ (D ∘ v) + M.map D *ᵥ v := by
  funext
  simp [mulVec, dotProduct, D.leibniz, Finset.sum_add_distrib, mul_comm]

lemma cov_mulVec {D : Derivation ℚ R R} {A : Matrix m m R} {B : Matrix n n R}
    {M : Matrix n m R} (h : B * M + M.map D = M * A) (v) :
    cov D B (M *ᵥ v) = M *ᵥ cov D A v := by
  rw [cov_apply, cov_apply, deriv_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← h,
    add_mulVec]
  abel

lemma cov_map {S : Type} [CommRing S] [Algebra ℚ S]
    {D : Derivation ℚ R R} {D' : Derivation ℚ S S}
    (f : R →+* S) (h : ∀ x, D' (f x) = f (D x))
    (A : Matrix n n R) (v) :
    cov D' (A.map f) (f ∘ v) = f ∘ cov D A v := by
  funext
  simp [cov_apply, mulVec, dotProduct, h]

variable {K : Type} [Field K] [CharZero K]

/-- The matrix term as a function of the derivation. -/
abbrev Coeff (K : Type) [Field K] [CharZero K] (n : Type) :=
  Derivation ℚ K K → Matrix n n K

def covK (A : Coeff K n) (D : Derivation ℚ K K) : End ℚ (n → K) :=
  cov D (A D)

/-- `none` indicates differentiation in the series variable. -/
def covA (A : Coeff K n) : Option (Derivation ℚ K K) → End ℚ (n → K⟦X⟧)
  | some D => cov (baseA D) (castA (A D))
  | none => cov dsA 0

def covL (A : Coeff K n) : Option (Derivation ℚ K K) → End ℚ (n → K⸨X⸩)
  | some D => cov (baseLaurent D) (castL (A D))
  | none => cov dsLaurent 0

def Horizontal (A : Coeff K m) (B : Coeff K n) (M : Matrix n m K) : Prop :=
  ∀ D, B D * M + M.map D = M * A D

def word {ι E : Type} [AddCommGroup E] [Module ℚ E] (f : ι → End ℚ E) :
    List ι → End ℚ E
  | [] => LinearMap.id
  | i :: w => (f i).comp (word f w)

@[simp]
lemma word_nil {ι E : Type} [AddCommGroup E] [Module ℚ E] (f : ι → End ℚ E) :
    word f [] = LinearMap.id := rfl

lemma word_cons {ι E : Type} [AddCommGroup E] [Module ℚ E] (f : ι → End ℚ E)
    (i : ι) (w) :
    word f (i :: w) = (f i).comp (word f w) := rfl

namespace Coords

variable (C : Coords K)

/-- Connection derivative in coordinate direction. -/
def dir (A : Coeff K n) (i : C.ι) : End ℚ (n → K) :=
  covK A (C.d i)

/-- Connection derivative in a coordinate or series direction. -/
def dirA (A : Coeff K n) (i : Option C.ι) : End ℚ (n → K⟦X⟧) :=
  covA A (i.map C.d)

def dirL (A : Coeff K n) (i : Option C.ι) : End ℚ (n → K⸨X⸩) :=
  covL A (i.map C.d)

/-- Span of connection derivatives through order `m`. -/
def jets (A : Coeff K n) (m : ℕ) (v : n → K) : Submodule K (n → K) :=
  Submodule.span K ((fun w => word (C.dir A) w v) '' {w | w.length ≤ m})

/-- Operator span through order `m`. -/
def orders (A : Coeff K n) (m : ℕ) : Submodule K⟦X⟧ (End ℚ (n → K⟦X⟧)) :=
  Submodule.span K⟦X⟧ (word (C.dirA A) '' {w | w.length ≤ m})

end Coords

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
