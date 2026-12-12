module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Setup
public import OAI.NumberTheory.Transcendence.Groups.RSys.BlockMap
public import OAI.NumberTheory.Transcendence.Groups.RSys.Biprod

/-!
# Betti payload

Raw Betti data on a normalized punctured line for a measurement
extension with a prescribed constant quotient of rank indexed by
`n`. We spell out several operations, including the data derivable
from a measurement target certificate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves Groups Matrix

variable {B : L.Base} {n F : Type} [DecidableEq n] [Fintype n]
  [DecidableEq F] [Fintype F] {I : Type}

/-- Raw Betti data.
* Coordinates in an integral basis `F ⊕ n`, first `H`, then
  quotient in a rational basis (`basis` maps to given Betti coordinates).
* Column vectors; `mon` transports along loops.
* Indexed readers (row vectors), writers with prescribed scaling. -/
structure Front (B : L.Base) (n F : Type) [DecidableEq n] [Fintype n] (I : Type) where
  basis : GL n ℚ
  mon : B.Loop → Matrix (F ⊕ n) (F ⊕ n) ℤ
  read : I → F ⊕ n → ℤ
  write : I → F → ℚ
  twist : I → ℕ

/-! ## Restriction of the quotient -/

variable {m : Type} [DecidableEq m] [Fintype m]

structure Subbasis (m n : Type) [DecidableEq m] [Fintype m] where
  basis : GL m ℚ
  push : Matrix n m ℤ
  left : Matrix m n ℤ

/-- Saturation: in these bases the map is integral with a left inverse. -/
def Subbasis.Fits (Z : Subbasis m n) (b : Matrix n m ℚ) (G : GL n ℚ) : Prop :=
  Z.left * Z.push = 1 ∧
    b * Z.basis.val = G.val * Z.push.map (algebraMap ℤ ℚ)

def Front.limitQuotient (M : Front B n F I) (Z : Subbasis m n) : Front B m F I where
  basis := Z.basis
  mon γ := fromBlocks 1 0 0 Z.left * M.mon γ * fromBlocks 1 0 0 Z.push
  read i := M.read i ᵥ* fromBlocks 1 0 0 Z.push
  write := M.write
  twist := M.twist

/-! ## Power maps and path functor -/

/-- We will restrict along `z ↦ z^e`: this is an admissible power
map from B to C if the map lands on the target and our cusp
neighborhood is sufficiently small. -/
structure Power (B C : L.Base) (e : ℕ) : Prop where
  pos : 0 < e
  ordinary : ∀ z : B.plane, (z : ℂ) ^ e ∈ C.plane
  small : (2 * B.a) ^ e ≤ C.a

namespace Power

variable {C : L.Base} {e : ℕ} (h : Power B C e)

def map : C(B.plane, C.plane) :=
  ⟨fun z => ⟨(z : ℂ)^e, h.ordinary z⟩, by fun_prop⟩

/-- Head away from the old anchor. -/
abbrev head : πpath C.anchor (h.map B.anchor) :=
  direct _ _

def path {x} (γ : πpath B.anchor x) : πpath C.anchor (h.map x) :=
  h.head.trans (γ.map h.map)

/-- Pushing forward a loop class. -/
def loop (γ : B.Loop) : C.Loop :=
  (h.path γ).trans h.head.symm

end Power

/-! ## Direct sum matrices -/

section Sum
variable (ff tt : I → Type)
variable (R : Type) [Zero R] [One R]

/-- Inclusions and projections for direct sum of sequences. -/
def inBoth (i : I) : Matrix ((Σ i, ff i) ⊕ (Σ i, tt i)) (ff i ⊕ tt i) R :=
  fromBlocks (blockIn ff R i) 0 0 (blockIn tt R i)

def outBoth (i : I) : Matrix (ff i ⊕ tt i) ((Σ i, ff i) ⊕ (Σ i, tt i)) R :=
  fromBlocks (blockOut ff R i) 0 0 (blockOut tt R i)

end Sum

section Sum
variable {ff tt : I → Type} [∀ i, Fintype (ff i)] [∀ i, Fintype (tt i)]
  [Fintype I] [DecidableEq I]

def bothMatrix {R : Type} [Semiring R]
    (M : ∀ i, Matrix (ff i ⊕ tt i) (ff i ⊕ tt i) R) :
    Matrix ((Σ i, ff i) ⊕ (Σ i, tt i)) ((Σ i, ff i) ⊕ (Σ i, tt i)) R :=
  ∑ i, inBoth _ _ _ i * M i * outBoth _ _ _ i

variable [∀ i, DecidableEq (tt i)]

/-- For pieces each with a single reader and writer, each with
identity basis. -/
def Front.gather (M : ∀ i, Front B (tt i) (ff i) Unit) :
    Front B (Σ i, tt i) (Σ i, ff i) I where
  basis := 1
  mon γ := bothMatrix (fun i => (M i).mon γ)
  read i := (M i).read () ᵥ* outBoth _ _ _ i
  write i := blockIn _ _ i *ᵥ (M i).write ()
  twist i := (M i).twist ()

end Sum

/-! ## Front of a measurement certificate -/

def stretch (S : Setup) : ℕ :=
  (2 * (S.u + S.f + S.t)).factorial

/-- Raw piece after pullback. -/
def piece (S : Setup) (h : Power B S.base (stretch S)) :
    Front B S.T S.F Unit where
  basis := 1
  mon γ := ((S.P.mon (h.loop γ))⁻¹.valᵀ).submatrix Sum.inr Sum.inr
  read _ := readVec S.P.η
  write _ := S.P.b.val *ᵥ fpart S.P.ηQ
  twist _ := S.r

def Suitable (B : L.Base) (S : I → Setup) : Prop :=
  ∀ i, Power B (S i).base (stretch (S i))

def blueprint [Fintype I] [DecidableEq I]
    (S : I → Setup) (h : Suitable B S) (Z : Subbasis n (Σ i, (S i).T)) :
    Front B n (Σ i, (S i).F) I :=
  (Front.gather fun i => piece _ (h i)).limitQuotient Z

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
