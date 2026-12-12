module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.PEquiv

/-!
# Doubling systems of groups

We use a dyadic sequence of general linear groups and their diagonal tori,
with block sum and permutation actions. This file packages their common structure
(`Blocks`), for use in the stable homology telescope.

Conventions: `permMatrix R σ` sends the `i`th basis vector to the `σ i`th basis vector;
we let permutations act on the general linear group by conjugation.
-/

@[expose] public section
noncomputable section

open Equiv

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable

universe u

/-- The number of rows at stage `r`. -/
def size : ℕ → ℕ := Nat.rec 1 (fun _ n ↦ n + n)

lemma size_zero : size 0 = 1 := rfl

lemma size_succ (r) : size (r+1) = size r + size r := rfl

lemma size_eq (r) : size r = 2^r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [size_succ, ih, pow_succ, mul_two]

lemma lt_size (r) : r < size r := by
  rw [size_eq]
  exact Nat.lt_two_pow_self

instance (r) : NeZero (size r) := ⟨Nat.ne_zero_of_lt (lt_size r)⟩

/-- The indexing set at stage `r`. -/
abbrev Rows (r : ℕ) := Fin (size r)

variable {r : ℕ}

/-- Split indices at the next stage into two halves. -/
def halves (r) : (Rows r ⊕ Rows r) ≃ Rows (r+1) := finSumFinEquiv

/-- Inclusion into first half of the indices (`Fin.castAdd`). -/
def left (i : Rows r) : Rows (r+1) := halves r (.inl i)

/-- Inclusion into second half of the indices (`Fin.natAdd`). -/
def right (i : Rows r) : Rows (r+1) := halves r (.inr i)

/-- Elimination principle at the next stage. -/
@[elab_as_elim]
theorem halves_cases {p : Rows (r+1) → Prop} (inl : ∀ i, p (left i)) (inr : ∀ i, p (right i))
    (j : Rows (r+1)) : p j := by
  obtain ⟨i|i, rfl⟩ := (halves r).surjective j
  · exact inl i
  · exact inr i

theorem sum_halves {M : Type*} [AddCommMonoid M] (f : Rows (r+1) → M) :
    ∑ j, f j = (∑ i, f (left i)) + ∑ i, f (right i) := by
  rw [← (halves r).sum_comp f, Fintype.sum_sum_type]
  rfl

@[simp] lemma left_inj {i j : Rows r} : left i = left j ↔ i = j := by simp [left]
@[simp] lemma right_inj {i j : Rows r} : right i = right j ↔ i = j := by simp [right]
@[simp] lemma left_ne_right (i j : Rows r) : left i ≠ right j := by simp [left, right]
@[simp] lemma right_ne_left (i j : Rows r) : right i ≠ left j := (left_ne_right _ _).symm

def swapHalves (r) : Perm (Rows (r+1)) :=
  (halves r).permCongr (sumComm _ _)

def permHalves (σ τ : Perm (Rows r)) : Perm (Rows (r+1)) :=
  (halves r).permCongr (sumCongr σ τ)

def interchange (r) : Perm (Rows (r+2)) :=
  ((sumCongr (halves r) (halves r)).trans (halves (r+1))).permCongr (sumSumSumComm ..)

@[simp]
lemma swapHalves_left (i : Rows r) : swapHalves r (left i) = right i := by
  simp [left, right, swapHalves, permCongr]

@[simp]
lemma swapHalves_right (i : Rows r) : swapHalves r (right i) = left i := by
  simp [left, right, swapHalves, permCongr]

@[simp]
lemma permHalves_left (σ τ : Perm (Rows r)) (i : Rows r) :
    permHalves σ τ (left i) = left (σ i) := by
  simp [left, permHalves, permCongr]

@[simp]
lemma permHalves_right (σ τ : Perm (Rows r)) (i : Rows r) :
    permHalves σ τ (right i) = right (τ i) := by
  simp [right, permHalves, permCongr]

@[simp]
lemma interchange_ll (i : Rows r) :
    interchange r (left (left i)) = left (left i) := by
  simp [left, interchange, permCongr]

@[simp]
lemma interchange_lr (i : Rows r) :
    interchange r (left (right i)) = right (left i) := by
  simp [left, right, interchange, permCongr]

@[simp]
lemma interchange_rl (i : Rows r) :
    interchange r (right (left i)) = left (right i) := by
  simp [left, right, interchange, permCongr]

@[simp]
lemma interchange_rr (i : Rows r) :
    interchange r (right (right i)) = right (right i) := by
  simp [right, interchange, permCongr]

/-- Abstract structure of dyadic sequence of groups with block sum and
compatible permutation actions. -/
structure Blocks where
  G : ℕ → Type u
  [grp (r : ℕ) : Group (G r)]
  block (r : ℕ) : G r × G r →* G (r+1)
  perm {r : ℕ} (σ : Perm (Rows r)) : G r →* G r
  perm_one {r : ℕ} (x : G r) : perm 1 x = x
  perm_mul {r : ℕ} (σ τ : Perm (Rows r)) (x : G r) :
    perm (σ * τ) x = perm σ (perm τ x)
  swap_block {r : ℕ} (x y : G r) :
    perm (swapHalves r) (block r (x, y)) = block r (y, x)
  perm_block {r : ℕ} (σ τ : Perm (Rows r)) (x y : G r) :
    perm (permHalves σ τ) (block r (x, y)) = block r (perm σ x, perm τ y)
  interchange_block {r : ℕ} (w x y z : G r) :
    perm (interchange r) (block (r+1) (block r (w, x), block r (y, z))) =
      block (r+1) (block r (w, y), block r (x, z))

attribute [instance] Blocks.grp

namespace Blocks

variable (B : Blocks)

/-- Stabilization: fill the second block with the identity element. -/
def stab (r : ℕ) : B.G r →* B.G (r+1) := (B.block r).comp (.inl ..)

/-- Doubling. -/
def dbl (r : ℕ) : B.G r →* B.G (r+1) := (B.block r).comp (.prod (.id _) (.id _))

lemma stab_apply (x : B.G r) : B.stab r x = B.block r (x, 1) := rfl
lemma dbl_apply (x : B.G r) : B.dbl r x = B.block r (x, x) := rfl

/-- A compatible family of homomorphisms. -/
@[ext]
structure Hom (B : Blocks) (C : Blocks) where
  map (r : ℕ) : B.G r →* C.G r
  map_block {r : ℕ} (x y : B.G r) :
    map (r+1) (B.block r (x, y)) = C.block r (map r x, map r y)
  map_perm {r : ℕ} (σ : Perm (Rows r)) (x : B.G r) :
    map r (B.perm σ x) = C.perm σ (map r x)

namespace Hom

def id : B.Hom B where
  map _ := .id _
  map_block _ _ := rfl
  map_perm _ _ := rfl

@[simp] lemma id_map : (id B).map r = .id _ := rfl

variable {B} {C : Blocks} {D : Blocks}

def comp (g : C.Hom D) (f : B.Hom C) : B.Hom D where
  map r := (g.map r).comp (f.map r)
  map_block _ _ := by simp only [MonoidHom.comp_apply, map_block]
  map_perm _ _ := by simp only [MonoidHom.comp_apply, map_perm]

@[simp] lemma comp_map (g : C.Hom D) (f : B.Hom C) :
    (g.comp f).map r = (g.map r).comp (f.map r) := rfl

lemma map_stab (f : B.Hom C) (x : B.G r) :
    f.map (r+1) (B.stab r x) = C.stab r (f.map r x) := by
  rw [stab_apply, stab_apply, map_block, map_one]

lemma map_dbl (f : B.Hom C) (x : B.G r) :
    f.map (r+1) (B.dbl r x) = C.dbl r (f.map r x) :=
  f.map_block x x

end Hom
end Blocks

/-! ### General linear groups -/

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

section Perm
variable {n : Type*} [DecidableEq n] [Fintype n]

variable (R) in
/-- Standard permutation matrices in GL (underlying matrix as
`Matrix.permMatrixHom`, i.e. `Equiv.Perm.permMatrix` on the inverse). -/
def permMatrix : Perm n →* GL n R :=
  MonoidHom.toHomUnits (M := Matrix n n R) {
    toFun := fun σ ↦ σ⁻¹.toPEquiv.toMatrix
    map_one' := by
      ext i j
      simp [Matrix.one_apply]
    map_mul' := by
      intro σ τ
      rw [mul_inv_rev, Perm.mul_def, toPEquiv_trans, PEquiv.toMatrix_trans]
  }

lemma permMatrix_apply (σ : Perm n) (i j : n) :
    permMatrix R σ i j = if i = σ j then 1 else 0 := by
  change σ⁻¹.toPEquiv.toMatrix i j = _
  simp [Equiv.symm_apply_eq]

lemma map_permMatrix (f : R →+* S) (σ : Perm n) :
    Matrix.GeneralLinearGroup.map f (permMatrix R σ) = permMatrix S σ := by
  ext i j
  change f _ = _
  rw [permMatrix_apply, permMatrix_apply]
  split <;> simp

variable (R) in
/-- Permute both rows and columns. -/
def permGL (σ : Perm n) : GL n R →* GL n R :=
  (MulAut.conj (permMatrix R σ)).toMonoidHom

lemma permGL_eq (σ : Perm n) (x : GL n R) :
    permGL R σ x = permMatrix R σ * x * (permMatrix R σ)⁻¹ := rfl

lemma permGL_apply (σ : Perm n) (x : GL n R) (i j : n) :
    permGL R σ x i j = x (σ⁻¹ i) (σ⁻¹ j) := by
  rw [permGL_eq, ← map_inv]
  change (σ⁻¹.toPEquiv.toMatrix * x.val * σ⁻¹⁻¹.toPEquiv.toMatrix : Matrix n n R) i j = _
  rw [inv_inv, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

private lemma permGL_eq_of (σ : Perm n) (x y : GL n R)
    (h : ∀ i j, x i j = y (σ i) (σ j)) : permGL R σ x = y := by
  ext i j
  rw [permGL_apply, h]
  simp

lemma map_permGL (f : R →+* S) (σ : Perm n) (x : GL n R) :
    Matrix.GeneralLinearGroup.map f (permGL R σ x) =
      permGL S σ (Matrix.GeneralLinearGroup.map f x) := by
  rw [permGL_eq, permGL_eq, map_mul, map_mul, map_inv, map_permMatrix]

end Perm

/-- Square matrices at a stage. -/
abbrev Mat (R : Type*) (r : ℕ) := Matrix (Rows r) (Rows r) R

variable (R) in
/-- Block diagonal ring homomorphism. -/
def blockMat (r : ℕ) : Mat R r × Mat R r →+* Mat R (r+1) :=
  (Matrix.reindexRingEquiv R (halves r)).toRingHom.comp {
    toFun := fun p ↦ Matrix.fromBlocks p.1 0 0 p.2
    map_zero' := Matrix.fromBlocks_zero
    map_one' := Matrix.fromBlocks_one
    map_add' := by
      intro x y
      simp [Matrix.fromBlocks_add]
    map_mul' := by
      intro x y
      simp [Matrix.fromBlocks_multiply]
  }

lemma blockMat_apply (p : Mat R r × Mat R r) (i j : Rows (r+1)) :
    blockMat R r p i j =
      Matrix.fromBlocks p.1 0 0 p.2 ((halves r).symm i) ((halves r).symm j) :=
  rfl

@[simp]
lemma blockMat_ll (p : Mat R r × Mat R r) (i j : Rows r) :
    blockMat R r p (left i) (left j) = p.1 i j := by
  simp [blockMat_apply, left]

@[simp]
lemma blockMat_lr (p : Mat R r × Mat R r) (i j : Rows r) :
    blockMat R r p (left i) (right j) = 0 := by
  simp [blockMat_apply, left, right]

@[simp]
lemma blockMat_rl (p : Mat R r × Mat R r) (i j : Rows r) :
    blockMat R r p (right i) (left j) = 0 := by
  simp [blockMat_apply, left, right]

@[simp]
lemma blockMat_rr (p : Mat R r × Mat R r) (i j : Rows r) :
    blockMat R r p (right i) (right j) = p.2 i j := by
  simp [blockMat_apply, right]

lemma blockMat_map (f : R →+* S) (x y : Mat R r) :
    (blockMat R r (x, y)).map f =
      blockMat S r (x.map f, y.map f) := by
  ext i j
  cases i using halves_cases <;> cases j using halves_cases <;> simp

variable (R) in
/-- Block diagonal map on GL. -/
def blockGL (r : ℕ) : GL (Rows r) R × GL (Rows r) R →* GL (Rows (r+1)) R :=
  ((blockMat R r).toMonoidHom.comp (.prodMap (Units.coeHom _) (Units.coeHom _))).toHomUnits

@[simp]
lemma blockGL_val (p : GL (Rows r) R × GL (Rows r) R) :
    (blockGL R r p).val = blockMat R r (p.1.val, p.2.val) := rfl

lemma map_blockGL (f : R →+* S) (x y : GL (Rows r) R) :
    Matrix.GeneralLinearGroup.map f (blockGL R r (x, y)) =
      blockGL S r (Matrix.GeneralLinearGroup.map f x, Matrix.GeneralLinearGroup.map f y) :=
  Units.ext (blockMat_map f x.val y.val)

private theorem quarter_cases {p : Rows (r+2) → Prop}
    (ll : ∀ i, p (left (left i))) (lr : ∀ i, p (left (right i)))
    (rl : ∀ i, p (right (left i))) (rr : ∀ i, p (right (right i)))
    (i : Rows (r+2)) : p i :=
  halves_cases (halves_cases ll lr) (halves_cases rl rr) i

lemma interchange_blockGL (w x y z : GL (Rows r) R) :
    permGL R (interchange r)
      (blockGL R (r+1) (blockGL R r (w, x), blockGL R r (y, z))) =
      blockGL R (r+1) (blockGL R r (w, y), blockGL R r (x, z)) := by
  apply permGL_eq_of
  intro i j
  simp only [blockGL_val]
  cases i using quarter_cases <;> cases j using quarter_cases <;>
    simp only [interchange_ll, interchange_lr, interchange_rl, interchange_rr,
      blockMat_ll, blockMat_lr, blockMat_rl, blockMat_rr]

variable (R) in
/-- Dyadic system of general linear groups. -/
abbrev generalLinear : Blocks where
  G r := GL (Rows r) R
  block := blockGL R
  perm := permGL R
  perm_one x := by simp [permGL_eq]
  perm_mul σ τ x := by simp [permGL_eq, mul_assoc]
  swap_block x y := by
    apply permGL_eq_of
    intro i j
    cases i using halves_cases <;> cases j using halves_cases <;> simp
  perm_block σ τ x y := by
    apply permGL_eq_of
    intro i j
    cases i using halves_cases <;> cases j using halves_cases <;> simp [permGL_apply]
  interchange_block := interchange_blockGL

lemma generalLinear_block : (generalLinear R).block r = blockGL R r := rfl

lemma generalLinear_perm (σ : Perm (Rows r)) :
    (generalLinear R).perm σ = permGL R σ := rfl

/-- Map induced on general linear groups. -/
abbrev glMap (f : R →+* S) : (generalLinear R).Hom (generalLinear S) where
  map _ := Matrix.GeneralLinearGroup.map f
  map_block := map_blockGL f
  map_perm := map_permGL f

lemma glMap_map (f : R →+* S) :
    (glMap f).map r = Matrix.GeneralLinearGroup.map f := rfl

lemma glMap_id : glMap (RingHom.id R) = .id _ := rfl

lemma glMap_comp (g : S →+* T) (f : R →+* S) :
    glMap (g.comp f) = (glMap g).comp (glMap f) := rfl

/-! ### Tori -/

/-- Points of a product of multiplicative groups. -/
abbrev Tor (n : Type*) (R : Type*) [CommRing R] := n → Rˣ

namespace Tor

variable {n : Type*}

def map (f : R →+* S) : Tor n R →* Tor n S :=
  (Units.map f).compLeft n

lemma map_apply (f : R →+* S) (x : Tor n R) (i : n) :
    map f x i = Units.map f (x i) := rfl

lemma map_id : map (RingHom.id R) = .id (Tor n R) := rfl

lemma map_comp (g : S →+* T) (f : R →+* S) :
    map (n := n) (g.comp f) = (map g).comp (map f) := rfl

variable (R) in
def eval (i : n) : Tor n R →* Rˣ :=
  Pi.evalMonoidHom (fun _ ↦ Rˣ) i

lemma eval_apply (i : n) (x : Tor n R) : eval R i x = x i := rfl

variable (R) in
def scalar (n : Type*) : Rˣ →* Tor n R :=
  MonoidHom.pi fun _ ↦ .id _

lemma scalar_apply (u : Rˣ) (i : n) : scalar R n u i = u := rfl

lemma map_scalar (f : R →+* S) (u : Rˣ) :
    map f (scalar R n u) = scalar S n (Units.map f u) := rfl

lemma eval_scalar (i : n) :
    (eval R i).comp (scalar R n) = .id _ := rfl

lemma scalar_eval [Subsingleton n] (i : n) :
    (scalar R n).comp (eval R i) = .id _ := by
  apply MonoidHom.ext
  intro x
  funext j
  rw [Subsingleton.elim j i]
  rfl

variable (R) in
def perm (σ : Perm n) : Tor n R →* Tor n R :=
  MonoidHom.pi fun i ↦ eval R (σ⁻¹ i)

lemma perm_apply (σ : Perm n) (x : Tor n R) (i : n) :
    perm R σ x i = x (σ⁻¹ i) := rfl

lemma map_perm (f : R →+* S) (σ : Perm n) (x : Tor n R) :
    map f (perm R σ x) = perm S σ (map f x) := rfl

section Diagonal
variable [DecidableEq n] [Fintype n]

variable (R) (n) in
/-- Inclusion of diagonal matrices. -/
def diagonal : Tor n R →* GL n R :=
  ((Matrix.diagonalRingHom n R).toMonoidHom.comp ((Units.coeHom R).compLeft n)).toHomUnits

@[simp]
lemma diagonal_val (x : Tor n R) :
    (diagonal R n x).val = Matrix.diagonal fun i ↦ (x i).val := rfl

lemma diagonal_injective : Function.Injective (diagonal R n) := by
  intro x y h
  funext i
  apply Units.ext
  simpa using congrArg (fun g : GL n R ↦ g i i) h

lemma map_diagonal (f : R →+* S) (x : Tor n R) :
    Matrix.GeneralLinearGroup.map f (diagonal R n x) = diagonal S n (map f x) := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  by_cases h : i = j <;> simp [h, map_apply]

lemma diagonal_perm (σ : Perm n) (x : Tor n R) :
    diagonal R n (perm R σ x) = permGL R σ (diagonal R n x) := by
  ext i j
  rw [permGL_apply]
  simp [Matrix.diagonal_apply, perm_apply]

lemma diagonal_scalar (u : Rˣ) :
    diagonal R n (scalar R n u) = Matrix.GeneralLinearGroup.scalar n u :=
  Units.ext rfl

lemma mem_range_diagonal (g : GL n R) :
    g ∈ Set.range (diagonal R n) ↔ ∀ i j, i ≠ j → g i j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ i j h
    simp [h]
  intro h
  let d := fun i ↦ g i i
  have eq : Matrix.diagonal d = g.val := by
    ext i j
    by_cases hij : i = j
    · simp [hij, d]
    · simp [hij, h i j hij]
  have hd : IsUnit d := Matrix.isUnit_diagonal.mp (eq.symm ▸ g.isUnit)
  exact ⟨fun i ↦ (hd.map (Pi.evalMonoidHom (fun _ ↦ R) i)).unit, Units.ext eq⟩

end Diagonal

variable (R) in
def block (r : ℕ) : Tor (Rows r) R × Tor (Rows r) R →* Tor (Rows (r+1)) R where
  toFun p i := Sum.elim p.1 p.2 ((halves r).symm i)
  map_one' := by
    funext i
    cases (halves r).symm i <;> rfl
  map_mul' x y := by
    funext i
    change _ = Sum.elim x.1 x.2 ((halves r).symm i) * Sum.elim y.1 y.2 ((halves r).symm i)
    cases (halves r).symm i <;> rfl

@[simp]
lemma block_left (p : Tor (Rows r) R × Tor (Rows r) R) (i : Rows r) :
    block R r p (left i) = p.1 i := by simp [block, left]

@[simp]
lemma block_right (p : Tor (Rows r) R × Tor (Rows r) R) (i : Rows r) :
    block R r p (right i) = p.2 i := by simp [block, right]

variable (R) in
def split (r : ℕ) : Tor (Rows (r+1)) R →* Tor (Rows r) R × Tor (Rows r) R :=
  (MonoidHom.pi fun i ↦ eval R (left i)).prod (MonoidHom.pi fun i ↦ eval R (right i))

lemma split_block :
    (split R r).comp (block R r) = .id _ := by
  refine MonoidHom.ext fun p ↦ Prod.ext ?_ ?_
  · exact funext (block_left p)
  · exact funext (block_right p)

lemma block_split :
    (block R r).comp (split R r) = .id _ := by
  refine MonoidHom.ext fun x ↦ funext fun i ↦ ?_
  cases i using halves_cases <;>
    simp only [MonoidHom.comp_apply, block_left, block_right] <;> rfl

lemma map_block (f : R →+* S) (x y : Tor (Rows r) R) :
    map f (block R r (x, y)) = block S r (map f x, map f y) := by
  funext i
  cases i using halves_cases <;> simp [map_apply]

lemma diagonal_block (x y : Tor (Rows r) R) :
    diagonal R _ (block R r (x, y)) =
      blockGL R r (diagonal R _ x, diagonal R _ y) := by
  ext i j
  cases i using halves_cases <;> cases j using halves_cases <;>
    simp [Matrix.diagonal_apply]

end Tor

variable (R) in
/-- Dyadic system of diagonal tori. -/
abbrev torus : Blocks where
  G r := Tor (Rows r) R
  block := Tor.block R
  perm := Tor.perm R
  perm_one _ := rfl
  perm_mul _ _ _ := rfl
  swap_block x y := by
    apply Tor.diagonal_injective
    rw [Tor.diagonal_perm, Tor.diagonal_block, Tor.diagonal_block]
    exact (generalLinear R).swap_block _ _
  perm_block σ τ x y := by
    apply Tor.diagonal_injective
    rw [Tor.diagonal_perm, Tor.diagonal_block, Tor.diagonal_block, Tor.diagonal_perm,
      Tor.diagonal_perm]
    exact (generalLinear R).perm_block _ _ _ _
  interchange_block w x y z := by
    apply Tor.diagonal_injective
    simp only [Tor.diagonal_perm, Tor.diagonal_block]
    exact (generalLinear R).interchange_block _ _ _ _

lemma torus_block : (torus R).block r = Tor.block R r := rfl

lemma torus_perm (σ : Perm (Rows r)) :
    (torus R).perm σ = Tor.perm R σ := rfl

/-- Map induced on tori. -/
abbrev torMap (f : R →+* S) : (torus R).Hom (torus S) where
  map _ := Tor.map f
  map_block := Tor.map_block f
  map_perm := Tor.map_perm f

lemma torMap_map (f : R →+* S) :
    (torMap f).map r = Tor.map f := rfl

lemma torMap_id : torMap (RingHom.id R) = .id _ := rfl

lemma torMap_comp (g : S →+* T) (f : R →+* S) :
    torMap (g.comp f) = (torMap g).comp (torMap f) := rfl

variable (R) in
/-- Inclusion of diagonal matrices, as a morphism of dyadic systems. -/
abbrev torToGL : (torus R).Hom (generalLinear R) where
  map _ := Tor.diagonal R _
  map_block := Tor.diagonal_block
  map_perm := Tor.diagonal_perm

lemma torToGL_map :
    (torToGL R).map r = Tor.diagonal R _ := rfl

lemma glMap_comp_torToGL (f : R →+* S) :
    (glMap f).comp (torToGL R) = (torToGL S).comp (torMap f) := by
  apply Blocks.Hom.ext
  funext r
  exact MonoidHom.ext (Tor.map_diagonal f)

end OAI.NumberTheory.Transcendence.MixedTate.KTheory.Stable
