module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
public import Mathlib.Data.Matrix.Block

/-!
# Joint clock spaces and operator filtration

Paper 6 §i15 (algebra) and §i16 (space for one active slot), with
**dual scalar clocks**. Scalar registers are now ordinary polynomials:
offsets translate the variables instead of multiplying by exponentials.
This turns all the gauges needed during exchange into affine substitutions,
which preserve a joint downward-closed finite mask (`Clock`).

We also replace explicit Weyl/shadow calculus with a finite matrix
filtration (`Filtered`). It has two types of conditions:

* limited degree rise, for joint and scalar degrees;
* limited degree drop **at every translated origin**, for flags consisting
  of a scalar variable and the slow variables in the same sample slice.

The former lets us budget space without boundary/truncation errors.
The latter will make it easy to conjugate filtered operators by gauges,
compose them, and re-express them via limited-order divided derivatives.

Here are standalone definitions and basic lemmas; in particular these
definitions are independent of estimates/parameters for their use in the
loop construction and arithmetic bridge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

/-- Mask lengths for the active slot (inclusive degree bounds). `I` indexes
samples, `C` scalar cells, and `Y` slow-clock coordinates. -/
structure Clock (I C Y : Type) where
  scalar : I → ℕ
  total : I → ℕ

namespace Clock

abbrev Alphabet (I C Y : Type) := (C ⊕ Y) × I

abbrev Mon (I C Y : Type) := Alphabet I C Y →₀ ℕ

variable {I C Y : Type}

/-! ## Degree functions -/

open Classical in
def totalGrade (i : I) : Mon I C Y →+ ℕ :=
  Finsupp.weight (fun x ↦ if x.2 = i then 1 else 0)

/-- `none` for the total, `some c` for the scalar cell. -/
def grade (i : I) : Option C → (Mon I C Y →+ ℕ)
  | none => totalGrade i
  | some c => ⟨⟨fun d ↦ d (.inl c, i), rfl⟩, fun _ _ ↦ rfl⟩

def InFlag (i : I) (c : C) : Alphabet I C Y → Prop
  | (.inl c', j) => j = i ∧ c' = c
  | (.inr _, j) => j = i

open Classical in
/-- Degree in a scalar variable combined with all the slow variables
of its slice. -/
def flag (i : I) (c : C) : Mon I C Y →+ ℕ :=
  Finsupp.weight (fun x ↦ if InFlag i c x then 1 else 0)

theorem grade_mono (i : I) (c : Option C) : Monotone (grade (Y := Y) i c) := by
  rintro d e h
  obtain ⟨a, rfl⟩ := le_iff_exists_add.mp h
  simp

@[simp] theorem grade_none (i : I) : (grade (Y := Y) (C := C) i none) = totalGrade i := rfl

@[simp] theorem grade_some (i : I) (c : C) (d : Mon I C Y) :
    grade i (some c) d = d (.inl c, i) := rfl

theorem totalGrade_single (i : I) (x : Alphabet I C Y) [Decidable (x.2 = i)] :
    totalGrade i (Finsupp.single x 1) = if x.2 = i then 1 else 0 := by
  simp [totalGrade, Finsupp.weight_single]

theorem flag_single (i : I) (c : C) (x : Alphabet I C Y) [Decidable (InFlag i c x)] :
    flag i c (Finsupp.single x 1) = if InFlag i c x then 1 else 0 := by
  simp [flag, Finsupp.weight_single]

section
variable [Fintype I] [Fintype C] [Fintype Y]

theorem totalGrade_eq_sum (i : I) (d : Mon I C Y) :
    totalGrade i d = ∑ x, d (x, i) := by
  classical
  rw [totalGrade, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type_right,
      Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · simp

theorem flag_eq_sum (i : I) (c : C) (d : Mon I C Y) :
    flag i c d = d (.inl c, i) + ∑ y, d (.inr y, i) := by
  classical
  rw [flag, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type_right,
      Finset.sum_eq_single i]
  · simp [Fintype.sum_sum_type, InFlag]
  · intro j _ hj; simp [Fintype.sum_sum_type, InFlag, hj]
  · simp
  · simp

end

/-! ## Indices -/

variable (k : Clock I C Y)

def cap (i : I) : Option C → ℕ
  | none => k.total i
  | some _ => k.scalar i

def Allows (d : Mon I C Y) : Prop :=
  ∀ i c, grade i c d ≤ k.cap i c

@[ext]
structure Idx where
  val : Mon I C Y
  mem : k.Allows val

def order [Fintype I] : ℕ :=
  ∑ i, k.total i

variable {k}

theorem Allows.mono {d e : Mon I C Y} (h : k.Allows e) (hle : d ≤ e) : k.Allows d :=
  fun i c ↦ (grade_mono i c hle).trans (h i c)

namespace Idx

instance : Zero k.Idx :=
  ⟨⟨0, fun _ _ ↦ by rw [map_zero]; exact Nat.zero_le _⟩⟩

@[simp] theorem val_zero : (0 : k.Idx).val = 0 := rfl

theorem val_injective : Function.Injective (val (k := k)) :=
  fun _ _ ↦ Idx.ext

instance : Inhabited k.Idx := ⟨0⟩

instance [DecidableEq I] [DecidableEq C] [DecidableEq Y] : DecidableEq k.Idx :=
  val_injective.decidableEq

theorem scalar_le (d : k.Idx) (i : I) (c : C) : d.val (.inl c, i) ≤ k.scalar i :=
  d.mem i (some c)

theorem total_le (d : k.Idx) (i : I) : totalGrade i d.val ≤ k.total i :=
  d.mem i none

variable [Fintype I] [Fintype C] [Fintype Y]

theorem degree_le (d : k.Idx) : d.val.degree ≤ k.order := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro i _
  rw [← totalGrade_eq_sum]
  exact d.total_le i

def toMon (k : Clock I C Y) : k.Idx ↪ PolyAction.Mon (Alphabet I C Y) k.order :=
  ⟨fun d ↦ ⟨d.val, d.degree_le⟩, fun _ _ h ↦ val_injective (congrArg PolyAction.Mon.val h)⟩

instance : Fintype k.Idx :=
  Fintype.ofInjective _ (toMon k).injective

theorem card_le (k : Clock I C Y) :
    Fintype.card k.Idx ≤ (k.order + 1) ^ Fintype.card (Alphabet I C Y) :=
  (Fintype.card_le_of_embedding (toMon k)).trans (PolyAction.Mon.card_le ..)

end Idx

/-! ## Affine substitutions -/

variable {R S : Type*}

section
variable [CommSemiring R]

/-- An upper matrix acts in blocks on the sample slices. On any slice,
each scalar column is an identity column (but slow columns can feed into
scalar rows at will). -/
structure Upper (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R) : Prop where
  sample : ∀ x y, x.2 ≠ y.2 → M x y = 0
  scalar : ∀ x i c [Decidable (x = (.inl c, i))],
    M x (.inl c, i) = if x = (.inl c, i) then 1 else 0

open scoped Matrix

namespace Upper

variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}

theorem sample_eq (h : Upper M) {x y} (hxy : M x y ≠ 0) : x.2 = y.2 :=
  by_contra fun he ↦ hxy (h.sample _ _ he)

theorem scalar_eq (h : Upper M) {x i c} (hxc : M x (.inl c, i) ≠ 0) :
    x = (.inl c, i) := by
  classical
  by_contra he
  exact hxc ((h.scalar ..).trans (ite_eq_right he))

theorem one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    Upper (1 : Matrix (Alphabet I C Y) (Alphabet I C Y) R) where
  sample x y h := by
    have : x ≠ y := fun e ↦ h (congrArg _ e)
    simp [this]
  scalar x i c := by
    intro inst
    simp [Matrix.one_apply]

theorem map [CommSemiring S] (h : Upper M) (f : R →+* S) :
    Upper (M.map f) where
  sample x y hxy := by simp [h.sample _ _ hxy]
  scalar x i c := by intro inst; rw [Matrix.map_apply, h.scalar, apply_ite f, map_one, map_zero]

theorem of_blocks [DecidableEq I] [DecidableEq C]
    (D : I → Matrix C Y R) (G : I → Matrix Y Y R) :
    Upper (Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 (D i) 0 (G i))) where
  sample x y h := by rw [Matrix.blockDiagonal_apply, ite_eq_right h]
  scalar x i c := by
    intro inst
    rw [Matrix.blockDiagonal_apply]
    rcases x with ⟨c' | y, j⟩
    · by_cases h : j = i <;> simp [h, Matrix.one_apply]
    · simp

variable [Fintype I] [Fintype C] [Fintype Y]

theorem mul (hM : Upper M) (hN : Upper N) : Upper (M * N) where
  sample x y h := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hx : x.2 = z.2
    · rw [hN.sample _ _ (hx ▸ h), mul_zero]
    · rw [hM.sample _ _ hx, zero_mul]
  scalar x i c := by
    intro inst
    classical
    rw [Matrix.mul_apply, Finset.sum_eq_single (.inl c, i)]
    · rw [hN.scalar, ite_eq_left rfl, mul_one, hM.scalar]
    · intro y _ hy; rw [hN.scalar, ite_eq_right hy, mul_zero]
    · simp

/-- A vector supported on the scalar variables is fixed. -/
theorem mulVec_eq (h : Upper M) {v : Alphabet I C Y → R}
    (hv : ∀ y i, v (.inr y, i) = 0) : M *ᵥ v = v := by
  classical
  funext x
  change ∑ z, M x z * v z = _
  rw [Finset.sum_eq_single x]
  · rcases x with ⟨c | y, i⟩
    · rw [h.scalar, ite_eq_left rfl, one_mul]
    · rw [hv, mul_zero]
  · rintro ⟨c | y, i⟩ _ hne
    · rw [h.scalar, ite_eq_right (Ne.symm hne), zero_mul]
    · rw [hv, mul_zero]
  · simp

end Upper

open Classical in
/-- Block-diagonal action solely on the slow variables. -/
def yMat (C : Type) (M : I → Matrix Y Y R) : Matrix (Alphabet I C Y) (Alphabet I C Y) R :=
  Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 0 0 (M i))

theorem yMat_eq [iI : DecidableEq I] [iC : DecidableEq C] (M : I → Matrix Y Y R) :
    yMat C M = Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 0 0 (M i)) := by
  unfold yMat
  congr!

theorem yMat_upper (M : I → Matrix Y Y R) :
    Upper (yMat C M) := by
  classical
  rw [yMat_eq]
  exact Upper.of_blocks _ _

theorem yMat_one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    yMat C (fun _ : I ↦ (1 : Matrix Y Y R)) = 1 := by
  simp only [yMat_eq, Matrix.fromBlocks_one]
  exact Matrix.blockDiagonal_one

theorem yMat_map [CommSemiring S] (M : I → Matrix Y Y R) (f : R →+* S) :
    (yMat C M).map f = yMat C (fun i ↦ (M i).map f) := by
  classical
  simp only [yMat_eq, Matrix.blockDiagonal_map _ f (map_zero f), Matrix.fromBlocks_map,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f)]

variable [Fintype I] [Fintype C] [Fintype Y]

theorem yMat_mul (M N : I → Matrix Y Y R) :
    yMat C (fun i ↦ M i * N i) = yMat C M * yMat C N := by
  classical
  simp [yMat_eq, ← Matrix.blockDiagonal_mul, Matrix.fromBlocks_multiply]

variable (k)

/-- Affine substitution on ordinary monomials. It suffices to truncate to
the mask, since the mask is invariant when the linear part is upper.
These matrices are transposed relative to `PolyAction.subMat`: they act
on coefficient columns (so multiply in reverse order). -/
def aff (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v : Alphabet I C Y → R) : Matrix k.Idx k.Idx R :=
  (PolyAction.subMat Idx.val Idx.val (PolyAction.affine M v)).transpose

open Classical in
def shift (v : Alphabet I C Y → R) : Matrix k.Idx k.Idx R := k.aff 1 v

def yLift (M : I → Matrix Y Y R) : Matrix k.Idx k.Idx R := k.aff (yMat C M) 0

theorem shift_eq [DecidableEq I] [DecidableEq C] [DecidableEq Y] (v : Alphabet I C Y → R) :
    k.shift v = k.aff 1 v := by
  unfold shift
  congr!

end

end Clock

/-! ## Matrix support relations -/

section
variable {m n k R S : Type*}

/-- A matrix has support contained in a given relation (output first). -/
def Routed [Zero R] (p : m → n → Prop) (M : Matrix m n R) : Prop :=
  ∀ ⦃x y⦄, M x y ≠ 0 → p x y

namespace Routed

variable {p : m → n → Prop} {M N : Matrix m n R}

section
variable [Zero R]

theorem zero : Routed p (0 : Matrix m n R) :=
  fun _ _ h ↦ (h rfl).elim

theorem eq_zero (h : Routed p M) {x y} (hxy : ¬ p x y) : M x y = 0 :=
  by_contra fun hn ↦ hxy (h hn)

theorem mono (h : Routed p M) {q : m → n → Prop} (hle : ∀ ⦃x y⦄, p x y → q x y) :
    Routed q M :=
  fun _ _ hn ↦ hle (h hn)

theorem one [One R] [DecidableEq m] {p : m → m → Prop} (hp : ∀ x, p x x) :
    Routed p (1 : Matrix m m R) := by
  intro x y hne
  by_cases h : x = y
  · rw [h]; apply hp
  · exact (hne (by simp [h])).elim

theorem map [Zero S] (h : Routed p M) (f : R → S) (hf : f 0 = 0) :
    Routed p (M.map f) := by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.map_apply, h.eq_zero hxy, hf])

end

theorem add [AddZeroClass R] (h : Routed p M) (h' : Routed p N) :
    Routed p (M + N) := by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.add_apply, h.eq_zero hxy, h'.eq_zero hxy, add_zero])

theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Matrix m n R}
    (h : ∀ i ∈ s, Routed p (f i)) : Routed p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Routed p) (fun _ _ ↦ add) zero h

theorem smul [Semiring R] (h : Routed p M) (a : R) : Routed p (a • M) := by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.smul_apply, h.eq_zero hxy, smul_zero])

theorem mul [Semiring R] [Fintype n] {q : n → k → Prop} {r : m → k → Prop}
    {N : Matrix n k R} (h : Routed p M) (h' : Routed q N)
    (hcomp : ∀ ⦃x y z⦄, p x y → q y z → r x z) :
    Routed r (M * N) := by
  intro x z hne
  by_contra hxz
  apply hne
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro y _
  by_cases hxy : p x y
  · have hyz : ¬q y z := fun hyz ↦ hxz (hcomp hxy hyz)
    rw [h'.eq_zero hyz, mul_zero]
  · rw [h.eq_zero hxy, zero_mul]

end Routed
end

/-! ## Operator filtration -/

namespace Clock

variable {I C Y : Type} {k k' k'' : Clock I C Y} {R : Type*}

/-- Allowed degree rise measured relative to the respective caps. -/
def RiseOK (k' k : Clock I C Y) (d e : Mon I C Y) : Prop :=
  ∀ i c, grade i c d + k.cap i c ≤ grade i c e + k'.cap i c

def RiseRel (d : k'.Idx) (e : k.Idx) : Prop :=
  RiseOK k' k d.val e.val

def DropRel (q : I → ℕ) (d : k'.Idx) (e : k.Idx) : Prop :=
  ∀ i c, flag i c e.val ≤ flag i c d.val + q i

theorem RiseOK.trans {d e f : Mon I C Y}
    (h : RiseOK k'' k' d e) (h' : RiseOK k' k e f) : RiseOK k'' k d f := by
  intro i c
  specialize h i c
  specialize h' i c
  omega

theorem RiseOK.allows {d e : Mon I C Y}
    (h : RiseOK k' k d e) (he : k.Allows e) : k'.Allows d := by
  intro i c
  specialize h i c
  specialize he i c
  omega

theorem RiseOK.add_iff {d e f : Mon I C Y} :
    RiseOK k' k (d + f) (e + f) ↔ RiseOK k' k d e := by
  unfold RiseOK
  simp only [map_add]
  apply forall₂_congr
  intro i c
  omega

theorem RiseRel.trans {d : k''.Idx} {e : k'.Idx} {f : k.Idx}
    (h : RiseRel d e) (h' : RiseRel e f) : RiseRel d f :=
  RiseOK.trans h h'

theorem RiseRel.refl (d : k.Idx) : RiseRel d d :=
  fun _ _ ↦ le_rfl

variable {q r : I → ℕ}

theorem DropRel.trans {d : k''.Idx} {e : k'.Idx} {f : k.Idx}
    (h : DropRel q d e) (h' : DropRel r e f) : DropRel (q + r) d f := by
  intro i c
  rw [Pi.add_apply, ← add_assoc]
  exact (h' i c).trans (Nat.add_le_add_right (h i c) _)

theorem DropRel.refl (d : k.Idx) : DropRel q d d :=
  fun _ _ ↦ Nat.le_add_right _ _

theorem DropRel.mono {d : k'.Idx} {e : k.Idx}
    (h : DropRel q d e) (hle : q ≤ r) : DropRel r d e :=
  fun i c ↦ (h i c).trans (Nat.add_le_add_left (hle i) _)

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R]

/-- Operator filtration. -/
structure Filtered (q : I → ℕ) (M : Matrix k'.Idx k.Idx R) : Prop where
  rise : Routed RiseRel M
  drop (u : Alphabet I C Y → R) :
    Routed (DropRel q) (k'.shift u * M * k.shift (-u))

namespace Filtered

variable {M N : Matrix k'.Idx k.Idx R}

theorem mono (h : Filtered q M) (hle : q ≤ r) : Filtered r M :=
  ⟨h.rise, fun u ↦ (h.drop u).mono fun _ _ hd ↦ hd.mono hle⟩

theorem zero : Filtered q (0 : Matrix k'.Idx k.Idx R) :=
  ⟨.zero, fun _ ↦ by rw [Matrix.mul_zero, Matrix.zero_mul]; exact .zero⟩

theorem add (h : Filtered q M) (h' : Filtered q N) : Filtered q (M + N) where
  rise := h.rise.add h'.rise
  drop u := by
    rw [Matrix.mul_add, Matrix.add_mul]
    exact (h.drop u).add (h'.drop u)

theorem smul (h : Filtered q M) (a : R) : Filtered q (a • M) where
  rise := h.rise.smul a
  drop u := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact (h.drop u).smul a

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Matrix k'.Idx k.Idx R}
    (h : ∀ i ∈ s, Filtered q (f i)) : Filtered q (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Filtered q) (fun _ _ ↦ add) zero h

end Filtered

def filteredSubmodule (k' k : Clock I C Y) (R : Type*) [CommRing R] (q : I → ℕ) :
    Submodule R (Matrix k'.Idx k.Idx R) where
  carrier := {M | Filtered q M}
  zero_mem' := Filtered.zero
  add_mem' := Filtered.add
  smul_mem' a _ h := Filtered.smul h a

@[simp] theorem mem_filteredSubmodule {M : Matrix k'.Idx k.Idx R} :
    M ∈ filteredSubmodule k' k R q ↔ Filtered q M :=
  Iff.rfl

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods
