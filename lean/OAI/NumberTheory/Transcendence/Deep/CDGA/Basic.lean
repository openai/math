module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Weak graded-commutative (differential) rings

`GA` bundles a ring of "total" elements together with homogeneous
subgroups indexed by ℤ. We have strict graded commutativity (odd
elements square to zero). The grading is weak in that those subgroups
need neither span the ring nor be independent. This allows e.g. products,
germs and quotients without finiteness hypotheses. In particular, when
making cochain complexes we must take the actual indicated homogeneous
pieces, not the larger total ring! Calculations (e.g., building maps) can
stay mostly in the total ring, avoiding degree casts.

`CDGA` adds a differential of degree +1 on this same total ring.

Maps `GA.Hom`, `CDGA.Hom` work across universes. Write `φ.f` for the ring
map. `GA.deg0` is a central subring; write `φ.f0` for its induced map.

`A.Piece i` is the homogeneous piece (a typed wrapper with value `x.val`
and proof `x.property` of membership in `A.deg i`; reduces typeclass and
proof-term costs compared to the plain subtype). `A.deg0` means `A.Piece 0`.
`A.incl i` and `A.incl0` are bundled inclusions. `A.pieceEquiv` identifies
the wrapper with the usual mathlib submodule.

Implementation tip: for a concrete construction `def foo : GA` (or CDGA)
where users need to interchange `foo.carrier` with a concrete type, consider
`@[implicit_reducible] def` (as on `CDGA.only` below) for better interop.
This lets `rw` and typeclass resolution unfold it at implicit args/unification,
without the `simp` discrimination issues and performance risk of `abbrev`
(which can let `simp` reduce away just some occurrences of projections).
Prefer one form (concrete type vs GA carrier) consistently in a proof where
possible; e.g. extra instances indexed on the concrete type may not synthesize
on the carrier.

The separate file using `Cx` gives the actual complex of abelian groups.
-/

@[expose] public section

universe u

namespace OAI.NumberTheory.Transcendence

/-- A ring with designated homogeneous subgroups, strictly graded-commutative.
Not required to equal the direct sum! -/
structure GA where
  /-- The total ring. -/
  carrier : Type u
  [instRing : Ring carrier]
  /-- Elements of each degree. -/
  deg : ℤ → AddSubgroup carrier
  /-- Parity involution. -/
  sign : carrier →+* carrier
  sign_sign (x) : sign (sign x) = x
  one_mem : 1 ∈ deg 0
  mul_mem {i j x y} : x ∈ deg i → y ∈ deg j → x * y ∈ deg (i + j)
  sign_even {i x} : Even i → x ∈ deg i → sign x = x
  sign_odd {i x} : Odd i → x ∈ deg i → sign x = -x
  comm_even {i x} : Even i → x ∈ deg i → ∀ y, x * y = y * x
  comm_odd {i x} : Odd i → x ∈ deg i → ∀ y, x * y = sign y * x
  mul_self_odd {i x} : Odd i → x ∈ deg i → x * x = 0

namespace GA

attribute [instance] instRing
instance : CoeSort GA (Type _) := ⟨carrier⟩

/-- A map preserving degrees and signs. -/
structure Hom (A B : GA) where
  f : A →+* B
  map_mem {i x} : x ∈ A.deg i → f x ∈ B.deg i
  map_sign (x : A) : f (A.sign x) = B.sign (f x)

attribute [simp] sign_sign one_mem Hom.map_sign

section
variable (A : GA) {i j : ℤ} {x y : A}

lemma sign_mem (h : x ∈ A.deg i) : A.sign x ∈ A.deg i := by
  rcases Int.even_or_odd i with hi | hi
  · rw [A.sign_even hi h]
    exact h
  · rw [A.sign_odd hi h]
    exact neg_mem h

@[simp] lemma sign_mem_iff : A.sign x ∈ A.deg i ↔ x ∈ A.deg i :=
  ⟨fun h => A.sign_sign x ▸ A.sign_mem h, A.sign_mem⟩

lemma sign_piece (h : x ∈ A.deg i) : A.sign x = if Odd i then -x else x := by
  split
  · exact A.sign_odd ‹_› h
  · exact A.sign_even (Int.not_odd_iff_even.mp ‹_›) h

lemma sign_deg_zero (h : x ∈ A.deg 0) : A.sign x = x :=
  A.sign_even Even.zero h

lemma sign_deg_one (h : x ∈ A.deg 1) : A.sign x = -x :=
  A.sign_odd odd_one h

lemma comm_deg_zero (h : x ∈ A.deg 0) (y : A) : x * y = y * x :=
  A.comm_even Even.zero h y

lemma comm_deg_one (h : x ∈ A.deg 1) (y : A) : x * y = A.sign y * x :=
  A.comm_odd odd_one h y

lemma comm_piece (h : x ∈ A.deg i) (k : y ∈ A.deg j) :
    x * y = if Odd (i * j) then -(y * x) else y * x := by
  simp only [Int.odd_mul]
  by_cases hi : Odd i
  · rw [A.comm_odd hi h, A.sign_piece k]
    simp only [hi, true_and]
    split
    · rw [neg_mul]
    · rfl
  · rw [A.comm_even (Int.not_odd_iff_even.mp hi) h, ite_eq_right (fun e => hi e.1)]

lemma mul_mem_of_add_eq {k} (e : i + j = k) (h : x ∈ A.deg i) (h' : y ∈ A.deg j) :
    x * y ∈ A.deg k :=
  e ▸ A.mul_mem h h'

lemma pow_mem (h : x ∈ A.deg i) (n : ℕ) : x ^ n ∈ A.deg (n * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact A.mul_mem ih h

/-- The commutative subring of degree zero elements. -/
def deg0Subring : Subring A where
  __ := A.deg 0
  one_mem' := A.one_mem
  mul_mem' := A.mul_mem

lemma mem_deg0Subring : x ∈ A.deg0Subring ↔ x ∈ A.deg 0 := Iff.rfl

/-- Typed elements of a given degree. Isomorphic to the subtype
`↥(A.deg i)`; use this wrapper for better instance synthesis. -/
structure Piece (i : ℤ) where
  val : A
  property : val ∈ A.deg i

/-- The commutative ring of elements of degree zero. -/
abbrev deg0 := A.Piece 0

instance : CoeOut (A.Piece i) A := ⟨Piece.val⟩
attribute [coe] Piece.val
attribute [simp] Piece.property

namespace Piece

variable {A}

@[ext] lemma ext {x y : A.Piece i} (h : (x : A) = y) : x = y := by
  cases x; cases y; cases h; rfl

lemma val_injective : Function.Injective (val : A.Piece i → _) :=
  fun _ _ => ext

@[simp, norm_cast] lemma val_inj {x y : A.Piece i} : (x : A) = y ↔ x = y :=
  val_injective.eq_iff

instance : Zero (A.Piece i) := ⟨⟨0, zero_mem _⟩⟩
instance : Add (A.Piece i) := ⟨fun x y => ⟨_, add_mem x.property y.property⟩⟩
instance : Neg (A.Piece i) := ⟨fun x => ⟨_, neg_mem x.property⟩⟩
instance : Sub (A.Piece i) := ⟨fun x y => ⟨_, sub_mem x.property y.property⟩⟩
instance : SMul ℕ (A.Piece i) := ⟨fun n x => ⟨_, nsmul_mem x.property n⟩⟩
instance : SMul ℤ (A.Piece i) := ⟨fun n x => ⟨_, zsmul_mem x.property n⟩⟩

instance : AddCommGroup (A.Piece i) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : One A.deg0 := ⟨⟨_, A.one_mem⟩⟩
instance : Mul A.deg0 := ⟨fun x y => ⟨_, A.mul_mem x.property y.property⟩⟩
instance : Pow A.deg0 ℕ := ⟨fun x n => ⟨_, A.deg0Subring.pow_mem x.property n⟩⟩
instance : NatCast A.deg0 := ⟨fun n => ⟨_, natCast_mem A.deg0Subring n⟩⟩
instance : IntCast A.deg0 := ⟨fun n => ⟨_, intCast_mem A.deg0Subring n⟩⟩

instance : CommRing A.deg0 where
  toRing := val_injective.ring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  mul_comm x y := ext (A.comm_deg_zero x.property y)

@[simp, norm_cast] lemma val_zero : ((0 : A.Piece i) : A) = 0 := rfl

@[simp, norm_cast] lemma val_add (x y : A.Piece i) :
    val (x + y) = (x : A) + y := rfl

@[simp, norm_cast] lemma val_sub (x y : A.Piece i) :
    val (x - y) = (x : A) - y := rfl

@[simp, norm_cast] lemma val_neg (x : A.Piece i) : val (-x) = -(x : A) := rfl

@[simp, norm_cast] lemma val_nsmul (n : ℕ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

@[simp, norm_cast] lemma val_zsmul (n : ℤ) (x : A.Piece i) : val (n • x) = n • (x : A) := rfl

@[simp, norm_cast] lemma val_one : ((1 : A.deg0) : A) = 1 := rfl

@[simp, norm_cast] lemma val_mul (x y : A.deg0) : val (x * y) = (x : A) * y := rfl

@[simp, norm_cast] lemma val_pow (x : A.deg0) (n : ℕ) : val (x ^ n) = (x : A) ^ n := rfl

@[simp, norm_cast] lemma val_natCast (n : ℕ) : ((n : A.deg0) : A) = n := rfl

@[simp, norm_cast] lemma val_intCast (n : ℤ) : ((n : A.deg0) : A) = n := rfl

@[simp, norm_cast] lemma val_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : A.deg0) : A) = ofNat(n) := rfl

@[simp] lemma val_eq_zero {x : A.Piece i} : (x : A) = 0 ↔ x = 0 :=
  (val_inj (y := 0))

@[simp] lemma mk_val (x : A.Piece i) (h : (x : A) ∈ A.deg i) :
    (⟨x, h⟩ : A.Piece i) = x := rfl

end Piece

@[simp] lemma sign_deg0 (x : A.deg0) : A.sign x = x :=
  A.sign_deg_zero x.property

lemma comm_deg0 (x : A.deg0) (y : A) : x * y = y * x :=
  A.comm_deg_zero x.property y

/-- Inclusion of a piece. -/
def incl (i : ℤ) : A.Piece i →+ A where
  toFun := Piece.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion of the degree-zero piece. -/
def incl0 : A.deg0 →+* A where
  __ := A.incl 0
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma incl_apply (i : ℤ) (x : A.Piece i) : A.incl i x = x := rfl

@[simp] lemma incl0_apply (x : A.deg0) : A.incl0 x = x := rfl

@[simp] lemma Piece.val_sum {ι} (s : Finset ι) (f : ι → A.Piece i) :
    ((∑ k ∈ s, f k : A.Piece i) : A) = ∑ k ∈ s, (f k : A) :=
  map_sum (A.incl i) f s

-- Do not index the instance search by the carrier projection, which
-- can reduce away for concrete constructions. deg0 already controls it.
instance : Algebra A.deg0 (no_index A.carrier) :=
  A.incl0.toAlgebra' A.comm_deg0

@[simp] lemma algebraMap_deg0 : algebraMap A.deg0 A = A.incl0 := rfl

lemma deg0_smul (r : A.deg0) (x : A) : r • x = (r : A) * x := rfl

lemma deg0_smul_mem (r : A.deg0) (h : x ∈ A.deg i) : r • x ∈ A.deg i :=
  A.mul_mem_of_add_eq (zero_add i) r.property h

/-- Homogeneous component as submodule over degree zero. -/
def degSubmodule (i : ℤ) : Submodule A.deg0 A where
  __ := A.deg i
  smul_mem' r := A.deg0_smul_mem r

instance : SMul A.deg0 (A.Piece i) :=
  ⟨fun r x => ⟨_, A.deg0_smul_mem r x.property⟩⟩

instance : Module A.deg0 (A.Piece i) :=
  Function.Injective.module _ (A.incl i) Piece.val_injective (fun _ _ => rfl)

@[simp, norm_cast] lemma Piece.val_smul (r : A.deg0) (x : A.Piece i) :
    Piece.val (r • x) = r • (x : A) := rfl

def inclLinear (i : ℤ) : A.Piece i →ₗ[A.deg0] A where
  __ := A.incl i
  map_smul' _ _ := rfl

@[simp] lemma inclLinear_apply (x : A.Piece i) : A.inclLinear i x = x := rfl

/-- A piece is exactly the subtype of elements of this degree. -/
def pieceEquiv (i : ℤ) : A.Piece i ≃ₗ[A.deg0] A.degSubmodule i where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma coe_pieceEquiv (x : A.Piece i) : (A.pieceEquiv i x : A) = x := rfl

@[simp] lemma coe_pieceEquiv_symm (x : A.degSubmodule i) :
    ((A.pieceEquiv i).symm x : A) = x := rfl

def deg0Equiv : A.deg0 ≃+* A.deg0Subring where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_deg0Equiv (x : A.deg0) : (A.deg0Equiv x : A) = x := rfl

@[simp] lemma coe_deg0Equiv_symm (x : A.deg0Subring) :
    (A.deg0Equiv.symm x : A) = x := rfl

/-- Factor an additive map through a degree piece. -/
def toPiece {G : Type*} [AddZeroClass G] (i : ℤ) (f : G →+ A)
    (h : ∀ z, f z ∈ A.deg i) : G →+ A.Piece i where
  toFun z := ⟨f z, h z⟩
  map_zero' := Piece.ext (map_zero f)
  map_add' x y := Piece.ext (map_add f x y)

@[simp] lemma coe_toPiece {G : Type*} [AddZeroClass G] (i : ℤ) (f : G →+ A)
    (h : ∀ z, f z ∈ A.deg i) (z : G) :
    (A.toPiece i f h z : A) = f z := rfl

/-- Factor a ring map through degree zero. -/
def toDeg0 {R : Type*} [NonAssocSemiring R] (f : R →+* A)
    (h : ∀ z, f z ∈ A.deg 0) : R →+* A.deg0 where
  __ := A.toPiece 0 f.toAddMonoidHom h
  map_one' := Piece.ext (map_one f)
  map_mul' x y := Piece.ext (map_mul f x y)

@[simp] lemma coe_toDeg0 {R : Type*} [NonAssocSemiring R] (f : R →+* A)
    (h : ∀ z, f z ∈ A.deg 0) (z : R) : (A.toDeg0 f h z : A) = f z := rfl

/-- A ring concentrating GA elements in nonnegative degrees, as regards
the designated homogeneous pieces. -/
def Nonneg : Prop := ∀ i : ℤ, i < 0 → A.deg i = ⊥

end

namespace Hom

variable {A B C D : GA}

lemma f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  f_injective (RingHom.ext h)

/-- Restriction to degree zero. -/
def f0 (φ : Hom A B) : A.deg0 →+* B.deg0 :=
  B.toDeg0 (φ.f.comp A.incl0) (fun x => φ.map_mem x.property)

@[simp] lemma coe_f0 (φ : Hom A B) (x : A.deg0) : (φ.f0 x : B) = φ.f x := rfl

lemma map_smul (φ : Hom A B) (r : A.deg0) (x : A) :
    φ.f (r • x) = φ.f0 r • φ.f x := map_mul φ.f (r : A) x

/-- Restriction to each degree. -/
def component (φ : Hom A B) (i : ℤ) : A.Piece i →+ B.Piece i :=
  B.toPiece i (φ.f.toAddMonoidHom.comp (A.incl i))
    (fun x => φ.map_mem x.property)

@[simp] lemma coe_component (φ : Hom A B) (i : ℤ) (x : A.Piece i) :
    (φ.component i x : B) = φ.f x := rfl

lemma component_smul (φ : Hom A B) (i : ℤ) (r : A.deg0) (x : A.Piece i) :
    φ.component i (r • x) = φ.f0 r • φ.component i x := GA.Piece.ext (φ.map_smul r x)

def id (A : GA) : Hom A A where
  f := .id _
  map_mem h := h
  map_sign _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  f := ψ.f.comp φ.f
  map_mem h := ψ.map_mem (φ.map_mem h)
  map_sign _ := by simp

@[simp] lemma id_f : (id A).f = .id _ := rfl
@[simp] lemma id_f0 : (id A).f0 = .id _ := rfl
@[simp] lemma id_component (i : ℤ) : (id A).component i = .id _ := rfl

@[simp] lemma comp_f (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).f = ψ.f.comp φ.f := rfl

@[simp] lemma comp_f0 (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).f0 = ψ.f0.comp φ.f0 := rfl

@[simp] lemma comp_component (ψ : Hom B C) (φ : Hom A B) (i : ℤ) :
    (ψ.comp φ).component i = (ψ.component i).comp (φ.component i) := rfl

@[simp] lemma id_comp (φ : Hom A B) : (id B).comp φ = φ := rfl

@[simp] lemma comp_id (φ : Hom A B) : φ.comp (id A) = φ := rfl

lemma comp_assoc (χ : Hom C D) (ψ : Hom B C) (φ : Hom A B) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

/-- The underlying ring map is surjective AND it's surjective on each degree. -/
structure Onto (φ : Hom A B) : Prop where
  surjective : Function.Surjective φ.f
  lifts {i y} : y ∈ B.deg i → ∃ x ∈ A.deg i, φ.f x = y

/-- The underlying ring map is injective AND reflects degree. -/
structure Embeds (φ : Hom A B) : Prop where
  injective : Function.Injective φ.f
  mem {i x} : φ.f x ∈ B.deg i → x ∈ A.deg i

/-- Bijective both on total ring and on degrees. -/
structure Bijective (φ : Hom A B) : Prop extends Onto φ where
  injective : Function.Injective φ.f

variable {φ : Hom A B} {ψ : Hom B C}

lemma congr_f {φ φ' : Hom A B} (h : φ = φ') (x : A) : φ.f x = φ'.f x :=
  h ▸ rfl

lemma left_inv {σ : Hom B A} (h : σ.comp φ = id A) :
    Function.LeftInverse σ.f φ.f := fun x => congr_f h x

lemma onto {σ : Hom B A} (h : φ.comp σ = id B) : φ.Onto where
  surjective y := ⟨σ.f y, congr_f h y⟩
  lifts hy := ⟨_, σ.map_mem hy, congr_f h _⟩

lemma embeds {σ : Hom B A} (h : σ.comp φ = id A) : φ.Embeds where
  injective := (left_inv h).injective
  mem {_ x} hx := left_inv h x ▸ σ.map_mem hx

lemma bijective {σ : Hom B A} (hl : σ.comp φ = id A) (hr : φ.comp σ = id B) :
    φ.Bijective :=
  ⟨onto hr, (left_inv hl).injective⟩

lemma Onto.comp (hψ : ψ.Onto) (hφ : φ.Onto) : (ψ.comp φ).Onto where
  surjective := hψ.surjective.comp hφ.surjective
  lifts hy := by
    obtain ⟨z, hz, rfl⟩ := hψ.lifts hy
    obtain ⟨x, hx, rfl⟩ := hφ.lifts hz
    exact ⟨x, hx, rfl⟩

lemma Embeds.comp (hψ : ψ.Embeds) (hφ : φ.Embeds) : (ψ.comp φ).Embeds where
  injective := hψ.injective.comp hφ.injective
  mem hx := hφ.mem (hψ.mem hx)

lemma Bijective.comp (hψ : ψ.Bijective) (hφ : φ.Bijective) : (ψ.comp φ).Bijective :=
  ⟨hψ.toOnto.comp hφ.toOnto, hψ.injective.comp hφ.injective⟩

lemma Onto.component_surjective (h : φ.Onto) (i : ℤ) :
    Function.Surjective (φ.component i) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := h.lifts hy
  exact ⟨⟨x, hx⟩, rfl⟩

lemma Onto.f0_surjective (h : φ.Onto) : Function.Surjective φ.f0 :=
  h.component_surjective 0

lemma component_injective (h : Function.Injective φ.f) (i : ℤ) :
    Function.Injective (φ.component i) := fun _ _ e =>
  GA.Piece.ext (h (congrArg GA.Piece.val e))

lemma f0_injective (h : Function.Injective φ.f) : Function.Injective φ.f0 :=
  component_injective h 0

lemma Bijective.embeds (h : φ.Bijective) : φ.Embeds where
  injective := h.injective
  mem hx := by
    obtain ⟨y, hy, e⟩ := h.lifts hx
    exact h.injective e ▸ hy

lemma Bijective.bijective (h : φ.Bijective) : Function.Bijective φ.f :=
  ⟨h.injective, h.surjective⟩

lemma Bijective.component_bijective (h : φ.Bijective) (i : ℤ) :
    Function.Bijective (φ.component i) :=
  ⟨component_injective h.injective i, h.component_surjective i⟩

lemma Bijective.f0_bijective (h : φ.Bijective) : Function.Bijective φ.f0 :=
  h.component_bijective 0

noncomputable def ringEquiv (φ : Hom A B) (h : φ.Bijective) : A ≃+* B :=
  RingEquiv.ofBijective φ.f h.bijective

noncomputable def symm (φ : Hom A B) (h : φ.Bijective) : Hom B A where
  f := (φ.ringEquiv h).symm
  map_mem {i y} hy := h.embeds.mem (by
    change (φ.ringEquiv h) ((φ.ringEquiv h).symm y) ∈ _
    simpa using hy)
  map_sign y := h.injective (by
    rw [map_sign]
    change (φ.ringEquiv h) ((φ.ringEquiv h).symm _) =
      B.sign ((φ.ringEquiv h) ((φ.ringEquiv h).symm y))
    simp)

@[simp] lemma symm_f_apply (h : φ.Bijective) (x : A) :
    (φ.symm h).f (φ.f x) = x := (φ.ringEquiv h).symm_apply_apply x

@[simp] lemma f_symm_apply (h : φ.Bijective) (y : B) :
    φ.f ((φ.symm h).f y) = y := (φ.ringEquiv h).apply_symm_apply y

@[simp] lemma symm_comp (h : φ.Bijective) : (φ.symm h).comp φ = id A :=
  ext (symm_f_apply h)

@[simp] lemma comp_symm (h : φ.Bijective) : φ.comp (φ.symm h) = id B :=
  ext (f_symm_apply h)

end Hom

/-- The derivation rules for an additive map d expected to define
a differential, before checking d² = 0. -/
structure IsD (A : GA) (d : A →+ A) : Prop where
  d_mem {i x} : x ∈ A.deg i → d x ∈ A.deg (i + 1)
  d_mul (x y : A) : d (x * y) = d x * y + A.sign x * d y
  d_sign (x : A) : d (A.sign x) = - A.sign (d x)

namespace IsD

variable {A : GA} {d : A →+ A}

lemma d_one (h : A.IsD d) : d 1 = 0 := by
  simpa using h.d_mul 1 1

lemma d_d_mul (h : A.IsD d) (x y : A) :
    d (d (x * y)) = d (d x) * y + x * d (d y) := by
  rw [h.d_mul, map_add, h.d_mul, h.d_mul, h.d_sign, A.sign_sign,
    neg_mul, add_assoc, add_neg_cancel_left]

/-- The subring where d² vanishes. -/
def squareKer (h : A.IsD d) : Subring A where
  carrier := {x | d (d x) = 0}
  zero_mem' := by simp
  one_mem' := by simp [h.d_one]
  add_mem' {x y} (hx : d (d x) = 0) hy := by simpa [hx] using hy
  neg_mem' {x} hx := by simpa using hx
  mul_mem' {x y} (hx : d (d x) = 0) (hy : d (d y) = 0) := by simp [h.d_d_mul, hx, hy]

end IsD
end GA

/-- Weakly graded, strictly graded-commutative differential ring. -/
structure CDGA extends GA where
  d : carrier →+ carrier
  d_mem {i x} : x ∈ deg i → d x ∈ deg (i + 1)
  d_mul (x y) : d (x * y) = d x * y + sign x * d y
  d_sign (x) : d (sign x) = - sign (d x)
  d_d (x) : d (d x) = 0

instance : CoeSort CDGA (Type _) := ⟨fun A => A.carrier⟩
instance : Coe CDGA GA := ⟨CDGA.toGA⟩

/-- Equip with differential from checked derivation rules and d² = 0. -/
abbrev GA.IsD.cdga {A : GA} {d : A →+ A} (h : A.IsD d) (h' : ∀ x, d (d x) = 0) :
    CDGA where
  toGA := A
  d := d
  d_d := h'
  __ := h

namespace CDGA

/-- Morphism of differential graded rings. -/
structure Hom (A B : CDGA) extends toGA : GA.Hom A B where
  map_d (x) : f (A.d x) = B.d (f x)

attribute [simp] d_sign d_d Hom.map_d

section
variable (A : CDGA)

lemma isD : A.IsD A.d := ⟨A.d_mem, A.d_mul, A.d_sign⟩

@[simp] lemma d_one : A.d 1 = 0 := A.isD.d_one

lemma sign_d (x : A) : A.sign (A.d x) = - A.d (A.sign x) := by simp

lemma d_smul (r : A.deg0) (x : A) :
    A.d (r • x) = A.d r * x + r • A.d x := by
  rw [A.deg0_smul, A.d_mul, A.sign_deg0, A.deg0_smul]

lemma d_pow {x : A} {i : ℤ} (hi : Even i) (hx : x ∈ A.deg i) (n : ℕ) :
    A.d (x ^ n) = (n : A) * x ^ (n - 1) * A.d x := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, A.d_mul, ih, map_pow, A.sign_even hi hx, Nat.cast_succ (n + 1),
        add_mul, one_mul, add_mul, mul_assoc _ (A.d x), ← A.comm_even hi hx (A.d x), ← mul_assoc,
        mul_assoc ((n + 1 : ℕ) : A), ← pow_succ]

lemma d_pow_deg0 (x : A.deg0) (n : ℕ) :
    A.d (x ^ n) = (n : A) * x ^ (n - 1) * A.d x :=
  A.d_pow Even.zero x.property n

/-- All cycles in total ring. -/
def cycles : Subring A where
  __ := A.d.ker
  one_mem' := A.d_one
  mul_mem' {x y} (hx : A.d x = 0) (hy : A.d y = 0) :=
    show A.d _ = 0 by rw [A.d_mul, hx, hy, zero_mul, mul_zero, add_zero]

lemma mem_cycles {x : A} : x ∈ A.cycles ↔ A.d x = 0 := Iff.rfl

/-- Cycles in degree zero. -/
def constants : Subring A.deg0 :=
  A.cycles.comap A.incl0

lemma mem_constants {x : A.deg0} : x ∈ A.constants ↔ A.d x = 0 := Iff.rfl

lemma d_smul_const (r : A.constants) (x : A) :
    A.d (r • x) = r • A.d x := by
  show A.d ((r : A.deg0) • x) = (r : A.deg0) • A.d x
  rw [A.d_smul, A.mem_constants.mp r.property, zero_mul, zero_add]

/-- Restriction of d to a degree. -/
def diff {i j : ℤ} (e : i + 1 = j) : A.Piece i →+ A.Piece j :=
  A.toPiece j (A.d.comp (A.incl i)) fun x => e ▸ A.d_mem x.property

@[simp] lemma coe_diff {i j : ℤ} (e : i + 1 = j) (x : A.Piece i) :
    (A.diff e x : A) = A.d x := rfl

@[simp] lemma diff_diff {i j k : ℤ} (e : i + 1 = j) (e' : j + 1 = k) (x : A.Piece i) :
    A.diff e' (A.diff e x) = 0 := GA.Piece.ext (A.d_d x)

end

namespace Hom
variable {A B C D : CDGA}

instance : Coe (Hom A B) (GA.Hom A B) := ⟨toGA⟩

lemma toGA_injective : Function.Injective (toGA : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {φ ψ : Hom A B} (h : ∀ x, φ.f x = ψ.f x) : φ = ψ :=
  toGA_injective (GA.Hom.ext h)

lemma congr_f {φ ψ : Hom A B} (h : φ = ψ) (x : A) : φ.f x = ψ.f x := h ▸ rfl

def id (A : CDGA) : Hom A A where
  toGA := .id _
  map_d _ := rfl

def comp (ψ : Hom B C) (φ : Hom A B) : Hom A C where
  toGA := ψ.toGA.comp φ.toGA
  map_d _ := by simp

@[simp] lemma id_toGA : (id A).toGA = .id _ := rfl

@[simp] lemma comp_toGA (ψ : Hom B C) (φ : Hom A B) :
    (ψ.comp φ).toGA = ψ.toGA.comp φ.toGA := rfl

@[simp] lemma id_comp (φ : Hom A B) : (id B).comp φ = φ := rfl

@[simp] lemma comp_id (φ : Hom A B) : φ.comp (id A) = φ := rfl

lemma comp_assoc (χ : Hom C D) (ψ : Hom B C) (φ : Hom A B) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := rfl

lemma map_diff (φ : Hom A B) {i j : ℤ} (e : i + 1 = j) (x : A.Piece i) :
    φ.component j (A.diff e x) = B.diff e (φ.component i x) :=
  GA.Piece.ext (φ.map_d x)

lemma cycles (φ : Hom A B) {x : A} (hx : x ∈ A.cycles) : φ.f x ∈ B.cycles :=
  B.mem_cycles.mpr (by rw [← φ.map_d, A.mem_cycles.mp hx, map_zero])

def constants (φ : Hom A B) : A.constants →+* B.constants :=
  (φ.f0.comp A.constants.subtype).codRestrict B.constants
    fun x => φ.cycles (x := (x.val : A)) x.property

@[simp] lemma coe_constants (φ : Hom A B) (x : A.constants) :
    (φ.constants x : B.deg0) = φ.f0 x := rfl

lemma bijective {φ : Hom A B} {σ : Hom B A}
    (hl : σ.comp φ = id A) (hr : φ.comp σ = id B) :
    φ.Bijective :=
  GA.Hom.bijective (σ := σ.toGA) (congrArg toGA hl) (congrArg toGA hr)

noncomputable def symm (φ : Hom A B) (h : φ.Bijective) : Hom B A where
  toGA := φ.toGA.symm h
  map_d _ := h.injective (by simp)

lemma symm_toGA (φ : Hom A B) (h : φ.Bijective) :
    (φ.symm h).toGA = φ.toGA.symm h := rfl

@[simp] lemma symm_comp (φ : Hom A B) (h : φ.Bijective) :
    (φ.symm h).comp φ = id A :=
  toGA_injective (GA.Hom.symm_comp h)

@[simp] lemma comp_symm (φ : Hom A B) (h : φ.Bijective) :
    φ.comp (φ.symm h) = id B :=
  toGA_injective (GA.Hom.comp_symm h)

@[simp] lemma symm_f_apply (φ : Hom A B) (h : φ.Bijective) (x : A) :
    (φ.symm h).f (φ.f x) = x := congr_f (symm_comp φ h) x

@[simp] lemma f_symm_apply (φ : Hom A B) (h : φ.Bijective) (y : B) :
    φ.f ((φ.symm h).f y) = y := congr_f (comp_symm φ h) y

end Hom

/-- Subring on which a map commutes with d; useful to check this on
generators. -/
def mapD (A B : CDGA) (φ : GA.Hom A B) : Subring A where
  carrier := {x | φ.f (A.d x) = B.d (φ.f x)}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by simp +contextual
  neg_mem' := by simp
  mul_mem' := by simp +contextual [d_mul]

lemma mem_mapD (A B : CDGA) (φ : GA.Hom A B) (x : A) :
    x ∈ mapD A B φ ↔ φ.f (A.d x) = B.d (φ.f x) := Iff.rfl

end CDGA

/-- Equip with zero differential. -/
abbrev GA.zeroD (A : GA) : CDGA where
  toGA := A
  d := 0
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_sign _ := by simp
  d_d _ := rfl

def GA.Hom.zeroD {A B : GA} (φ : Hom A B) : A.zeroD.Hom B.zeroD where
  toGA := φ
  map_d _ := map_zero _

/-! ## Rings concentrated in degree zero, and their adjunctions -/

section
variable (R : Type*) [CommRing R]

def GA.onlyDeg (i : ℤ) : AddSubgroup R := if i = 0 then ⊤ else ⊥

private lemma mem_onlyDeg {i : ℤ} {x : R} : x ∈ GA.onlyDeg R i ↔ i = 0 ∨ x = 0 := by
  by_cases h : i = 0 <;> simp [h, GA.onlyDeg]

/-- A commutative ring as CDGA concentrated in degree zero. -/
@[implicit_reducible] def CDGA.only : CDGA where
  carrier := R
  deg := GA.onlyDeg R
  sign := RingHom.id R
  sign_sign _ := rfl
  one_mem := by simp [mem_onlyDeg]
  mul_mem hx hy := by
    rw [mem_onlyDeg] at hx hy ⊢
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl <;> simp
    · simp
  sign_even _ _ := rfl
  sign_odd hi hx := by
    rcases (mem_onlyDeg R).mp hx with e | rfl
    · simp [e] at hi
    · simp
  comm_even _ _ _ := mul_comm _ _
  comm_odd _ _ _ := mul_comm _ _
  mul_self_odd hi hx := by
    rcases (mem_onlyDeg R).mp hx with e | rfl
    · simp [e] at hi
    · simp
  d := 0
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_sign _ := by simp
  d_d _ := rfl

@[simp] lemma CDGA.only_d : (only R).d = 0 := rfl

namespace GA

/-- A commutative ring as GA concentrated in degree zero. -/
abbrev only : GA := (CDGA.only R).toGA

@[simp] lemma only_sign : (only R).sign = .id _ := rfl

lemma mem_only_deg (x : R) (i : ℤ) : x ∈ (only R).deg i ↔ i = 0 ∨ x = 0 :=
  mem_onlyDeg R

lemma mem_only_zero (x : R) : x ∈ (only R).deg 0 :=
  (mem_only_deg R x 0).mpr (Or.inl rfl)

lemma only_nonneg : (only R).Nonneg := by
  intro i hi
  show onlyDeg R i = _
  exact ite_eq_right hi.ne

/-- Identify R with the degree zero piece. -/
def onlyEquiv : R ≃+* (only R).deg0 where
  toFun x := ⟨x, mem_only_zero R x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma coe_onlyEquiv (x : R) : (onlyEquiv R x : only R) = x := rfl

@[simp] lemma onlyEquiv_symm (x : (only R).deg0) : (onlyEquiv R).symm x = (x : only R) := rfl

variable {R} {A : GA}

/-- Extend a ring map into degree zero. -/
def onlyLift (φ : R →+* A.deg0) : Hom (only R) A where
  f := A.incl0.comp φ
  map_mem {i x} hx := by
    rcases (mem_only_deg R x i).mp hx with rfl | rfl
    · exact (φ x).property
    · simp
  map_sign x := (A.sign_deg0 (φ x)).symm

@[simp] lemma onlyLift_f (φ : R →+* A.deg0) (x : R) :
    (onlyLift φ).f x = φ x := rfl

@[simp] lemma onlyLift_f0 (φ : R →+* A.deg0) (x : (only R).deg0) :
    (onlyLift φ).f0 x = φ ((onlyEquiv R).symm x) := rfl

/-- Adjunction of commutative ring inclusion and degree zero. -/
def onlyLiftEquiv : (R →+* A.deg0) ≃ Hom (only R) A where
  toFun := onlyLift
  invFun φ := φ.f0.comp (onlyEquiv R)
  left_inv _ := rfl
  right_inv _ := rfl

def onlyMap {S : Type*} [CommRing S] (φ : R →+* S) : Hom (only R) (only S) :=
  onlyLift ((onlyEquiv S).toRingHom.comp φ)

@[simp] lemma onlyMap_f {S : Type*} [CommRing S] (φ : R →+* S) :
    (onlyMap φ).f = φ := rfl

end GA
end

namespace CDGA
variable {R S : Type*} [CommRing R] [CommRing S] {A : CDGA}

/-- Extend a ring map into constants. -/
def onlyLift (φ : R →+* A.constants) : Hom (only R) A where
  toGA := GA.onlyLift (A.constants.subtype.comp φ)
  map_d x := (map_zero _).trans (A.mem_constants.mp (φ x).property).symm

@[simp] lemma onlyLift_f (φ : R →+* A.constants) (x : R) :
    (onlyLift φ).f x = (φ x : A.deg0) := rfl

@[simp] lemma onlyLift_f0 (φ : R →+* A.constants) (x : (only R).deg0) :
    (onlyLift φ).f0 x = φ ((GA.onlyEquiv R).symm x) := rfl

def onlyLiftEquiv : (R →+* A.constants) ≃ Hom (only R) A where
  toFun := onlyLift
  invFun φ := (φ.f0.comp (GA.onlyEquiv R).toRingHom).codRestrict A.constants fun x =>
    A.mem_constants.mpr ((φ.map_d x).symm.trans (map_zero _))
  left_inv _ := rfl
  right_inv _ := rfl

def onlyMap (φ : R →+* S) : Hom (only R) (only S) := (GA.onlyMap φ).zeroD

@[simp] lemma onlyMap_f (φ : R →+* S) : (onlyMap φ).f = φ := rfl

end CDGA

end OAI.NumberTheory.Transcendence
