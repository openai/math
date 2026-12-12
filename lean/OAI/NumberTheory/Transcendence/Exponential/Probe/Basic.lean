module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

/-!
# Displacement boards, phases and reads

Fixed finite combinatorial data for the probes in the exponential argument (paper 4).
Our proof has a nonlinear variant of the masking mechanism; see later modules.

A slot consists of one A island followed by `ib` B islands. Displacements `T` and
the modulus `n` are independent of Galois place. At each place we will also have a
`Pad`, a not-necessarily-linear map. The reads are the probe outcomes on the final
r-by-c grid (each cell labeled independently).

The reference condition will be used just at the distinguished complex realization.
It says all probe outputs in one slot are jointly uniform (for uniform labels).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

structure Board where
  s : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  U : ℕ
  L : ℕ
  stride : ℕ
  ib : ℕ
  r : ℕ
  c : ℕ
  I : Option (Fin ib) → Type
  W : Type
  M : Type
  T : (i : Option (Fin ib)) → Fin L → Matrix W (I i) ℤ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  [nz_ib : NeZero ib]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
  [finI : ∀ i, Fintype (I i)]
  [finW : Fintype W]
  [finM : Fintype M]
  [decI : ∀ i, DecidableEq (I i)]
  [decW : DecidableEq W]
  [decM : DecidableEq M]
  [neI : ∀ i, Nonempty (I i)]

namespace Board

attribute [instance] nz_s nz_b nz_n nz_m nz_U nz_L nz_stride nz_ib nz_r nz_c
attribute [instance] finI finW finM decI decW decM neI

open scoped Matrix

variable (B : Board)

/-- `none` is A, `some j` the j-th B. -/
abbrev Island := Option (Fin B.ib)

abbrev Slot := Fin B.L
abbrev Row := Fin B.r
abbrev Col := Fin B.c
abbrev Cell := B.Row × B.Col

/-- Positional exponent used in the exponential kernel. -/
def pos (i : B.Island) (k : B.Slot) : ℕ :=
  k.val * B.stride + i.elim 0 (fun j => j.val + 1)

abbrev Pad := (i : B.Island) → (B.M → ZMod B.n) → B.I i → ZMod B.n
abbrev Label := (B.W → ZMod B.n) × (B.M → ZMod B.n)
abbrev Sig := B.Cell → B.Label

abbrev Arg (i : B.Island) := B.Cell → B.I i → Fin B.U
abbrev Reads (i : B.Island) := B.Cell → B.I i → ZMod B.n

abbrev Ia := B.Cell × B.I none
abbrev Ib := (j : Fin B.ib) × B.Cell × B.I (some j)
abbrev PayloadA := B.Ia → Fin B.m
abbrev PayloadB := B.Ib → Fin B.m
abbrev RailA := B.Ia → Fin B.U
abbrev RailB := B.Ib → Fin B.U

noncomputable def probe (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Label) :
    B.I i → ZMod B.n :=
  z.1 ᵥ* (B.T i k).map (fun a => (a : ZMod B.n)) + pad i z.2

noncomputable def reads (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Sig) : B.Reads i :=
  fun x => B.probe pad i k (z x)

def Reference (pad : B.Pad) : Prop :=
  ∃ t > 0, ∀ k : B.Slot, ∃ e : B.Sig ≃ ((i : B.Island) → B.Reads i) × Fin t,
    ∀ z i, (e z).1 i = B.reads pad i k z

theorem nonempty_ib : Nonempty B.Ib :=
  ⟨⟨0, Classical.choice inferInstance⟩⟩

end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe
