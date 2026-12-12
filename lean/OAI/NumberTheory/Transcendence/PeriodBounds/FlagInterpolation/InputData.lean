module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ

/-!
# FlagInterpolation: input language

Project credits throughout, in particular substantial reuse and adaptation from
`OAI.NumberTheory.Transcendence.Schanuel.MovingFlags` (e.g. Profile, WeightScale) and `OAI.NumberTheory.Transcendence.IteratedPeriods.Light`.
Conventions closer to Estimates, e.g. direct tape data and degree/weight signs.

Main data: `Pack u I`, a weight and three tapes. We use three slots as in *p-adic Schanuel*.
We get the two-slot version as a special case (repeat).
Tapes on coordinate spaces with entries in `UltraGerm u ℂ` (field of sequences
modulo eventual equality). Equivalently within any fixed index bound,
these are sequences of tapes.

Two generic scales `Splits` with s ≥ a, called limits; actual scales can vary
within the limit as in *Arithmetic estimates* Theorem 5.2. Slot-specific matrix growth and error bounds.

Here are also some definitions for the interface (e.g. strict arrow criteria).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix

variable {Ω I J : Type*} {u : Ultrafilter Ω}

section

variable {R : Type*}

/-- Collect vectors as a vector of germs; cf. `matrixGerm` on matrices.
Compare also `OAI.NumberTheory.Transcendence.PadicSchanuel.PolynomialContact`. -/
def fuseVec (u : Ultrafilter Ω) (x : Ω → I → R) : I → UltraGerm u R :=
  fun i => seqGerm u (fun ω => x ω i)

variable [Field R]

/-- Collect subspaces as a subspace over germs. -/
def fuseSpace (u : Ultrafilter Ω) (V : Ω → Submodule R (I → R)) :
    Submodule (UltraGerm u R) (I → UltraGerm u R) where
  carrier := {y | ∃ x, fuseVec u x = y ∧ ∀ᶠ ω in u, x ω ∈ V ω}
  zero_mem' := ⟨fun _ => 0, rfl, Eventually.of_forall fun ω => (V ω).zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨fun ω => x ω + y ω, rfl, (hx.and hy).mono fun ω h => (V ω).add_mem h.1 h.2⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl,hx⟩
    induction a using Germ.inductionOn with
    | _ a =>
      exact ⟨fun ω => a ω • x ω, rfl, hx.mono fun ω h => (V ω).smul_mem _ h⟩

def fuse (u : Ultrafilter Ω) (F : Ω → Tape R I) : Tape (UltraGerm u R) I :=
  fun p => fuseSpace u (fun ω => F ω p)

end

/-! ### Weights -/

/-- Respects increasing weights. -/
abbrev Weighted {R : Type*} [Zero R] (w : I → ℤ) (v : J → ℤ) (M : Matrix J I R) : Prop :=
  ShiftGE (-v) (-w) 0 M

/-- Canonical moving frame for specifying bounds, not rounded to radix.
Using `exp` and `log` to stay invertible even if k is zero. -/
def realD [DecidableEq I] (k : ℝ) (w : I → ℤ) : Matrix I I ℂ :=
  diagonal fun i => (Real.exp (-(w i:ℝ) / 2 * Real.log k) : ℂ)

variable (K : LogScale u)

def tilt [DecidableEq I] (w : I → ℤ) : Matrix I I (UltraGerm u ℂ) :=
  matrixGerm u (fun ω => realD (K.height ω) w)

/-- Viewing a matrix in moving coordinates. -/
def turn [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (w : I → ℤ) (v : J → ℤ) (M : Matrix J I (UltraGerm u ℂ)) :=
  (tilt K v)⁻¹ * M * tilt K w

/-! ### Slots -/

/-- Limiting exponents. Equality allowed (middle slot ignored). -/
structure Splits where
  s : ℝ
  a : ℝ
  pos : 0 < a
  le : a ≤ s
  lt : s < 1

variable (ξ : Splits)

/-- The ramp grows like k^(b+o(1)). -/
structure Pitch (b : ℝ) (S : LogScale u) : Prop where
  below (c : ℝ) : c < b → ∀ᶠ ω in u, K.height ω ^ c ≤ S.height ω
  above (c : ℝ) : b < c → ∀ᶠ ω in u, S.height ω ≤ K.height ω ^ c

/-- Cost of a matrix allowed for computing meets/joins in a slot.
Exp of O(k^(b+o(1))) respectively subpower of k, entrywise. -/
def Thin (r : Fin 3) (M : Matrix J I (UltraGerm u ℂ)) : Prop :=
  match r with
  | 0 => ∃ S, Pitch K ξ.s S ∧ S.All .mild M
  | 1 => ∃ S, Pitch K ξ.a S ∧ S.All .mild M
  | 2 => K.log.All .sub M

/-- Error allowed at stability constant C.
Bound by exp(-C k), respectively exp(-c k^(b+o(1))) for some c > 0. -/
def Mist (C : ℝ) (r : Fin 3) {α : Type*} [Norm α] (x : UltraGerm u α) : Prop :=
  match r with
  | 0 => K.Bound x (-C)
  | 1 => ∃ S, Pitch K ξ.s S ∧ S.Low x
  | 2 => ∃ S, Pitch K ξ.a S ∧ S.Low x

/-- Near-identity perturbation. -/
def Nearby [Fintype I] [DecidableEq I] (C : ℝ) (r : Fin 3) (F G : Tape (UltraGerm u ℂ) I) : Prop :=
  ∃ M : Matrix I I (UltraGerm u ℂ),
    push M F = G ∧ ∀ i j, Mist K ξ C r ((M - 1) i j)

/-- Frame bound in moving coordinates. M is in lattice coordinates.
Both directions required. -/
def Feasible [Fintype I] [DecidableEq I] (r : Fin 3) (w : I → ℤ)
    (M : Matrix I I (UltraGerm u ℂ)) : Prop :=
  Thin K ξ r ((tilt K w)⁻¹ * M) ∧ Thin K ξ r (M⁻¹ * tilt K w)

/-- Two tapes having a common adapted basis of the required cost. -/
def Joint [Fintype I] [DecidableEq I] (r : Fin 3) (w : I → ℤ)
    (F G : Tape (UltraGerm u ℂ) I) : Prop :=
  ∃ M d e, Shows F d M ∧ Shows G e M ∧ Feasible K ξ r w M

/-! ### Pack -/

@[ext]
structure Pack (u : Ultrafilter Ω) (I : Type*) where
  wt : I → ℤ
  flag : Fin 3 → Tape (UltraGerm u ℂ) I

namespace Pack

def Valid (N : ℕ) (X : Pack u I) : Prop := ∀ r, Fits N (X.flag r)

def pair (X : Pack u I) (Y : Pack u J) : Pack u (I ⊕ J) where
  wt := Sum.elim X.wt Y.wt
  flag r := pairTape (X.flag r) (Y.flag r)

def one (w : I → ℤ) (F : Tape (UltraGerm u ℂ) I) : Pack u I := ⟨w,fun _ => F⟩

def two (w : I → ℤ) (F G : Tape (UltraGerm u ℂ) I) : Pack u I := ⟨w,![F,G,G]⟩

variable [Fintype I]

structure Arrow (X : Pack u I) (Y : Pack u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop where
  small : K.log.All .sub M
  weight : Weighted X.wt Y.wt M
  maps (r : Fin 3) : Maps (X.flag r) (Y.flag r) (M.map (glow u))

variable [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Sufficient criterion for strict pullback.
Arrow with a weight retraction, and a retraction for each slot with the slot bound. -/
structure Inj (X : Pack u I) (Y : Pack u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop
    extends Arrow K X Y M where
  retract : ∃ B : Matrix I J (UltraGerm u ℂ), Weighted Y.wt X.wt B ∧ B * M.map (glow u) = 1
  slot (r : Fin 3) : ∃ B, Maps (Y.flag r) (X.flag r) B ∧ B * M.map (glow u) = 1 ∧
    Thin K ξ r (turn K Y.wt X.wt B)

/-- Sufficient criterion for strict pushforward, dual. -/
structure Onto (X : Pack u I) (Y : Pack u J) (M : Matrix J I (UltraGerm u ℤ)) : Prop
    extends Arrow K X Y M where
  split : ∃ B : Matrix I J (UltraGerm u ℂ), Weighted Y.wt X.wt B ∧ M.map (glow u) * B = 1
  slot (r : Fin 3) : ∃ B, Maps (Y.flag r) (X.flag r) B ∧ M.map (glow u) * B = 1 ∧
    Thin K ξ r (turn K Y.wt X.wt B)

end Pack

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
