module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import OAI.NumberTheory.Langlands.OpenSubgroup
public import OAI.NumberTheory.Langlands.QpBar
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two-list probes for local comparison: input data

Single comparison `ι`. The mask is an open subgroup
`S` of `AbsGal ℚ`. Using this directly as the group of the Galois representations
avoids transporting fields during arithmetic testing. Local conditions will use
all choices of localization at once.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Two lists of blocks and algebraic colors (P8). -/
structure ProbeData (ι : QpBar ℓ ≃+* ℂ) (S : OpenSubgroup (AbsGal ℚ)) where
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  V : I ⊕ J → FRep (QpBar ℓ) S
  x : S → I → ℂ
  y : S → J → ℂ
  /-- Common HT span bound. -/
  k : ℕ
  /-- Pay sharp harmonic rate if `true`. -/
  sharp : Bool

attribute [instance] ProbeData.finI ProbeData.finJ

/-- A compact pulse. -/
structure Pulse where
  D : ℝ
  a : ℝ → ℝ

/-- Pulse after weighting for the additive Haar metric. -/
def Pulse.f (p : Pulse) (x : ℝ) := Real.exp (x / 2) * p.a x

/-- Extra data at a retained prime away from ℓ. -/
structure Mark (S : OpenSubgroup (AbsGal ℚ)) where
  /-- Global color subgroup. -/
  N : OpenSubgroup (AbsGal ℚ)
  /-- Width bound, i.e. upper bound on monodromy string lengths; here by dimension. -/
  l : ℕ
  /-- Distinguished positive degree. -/
  n : ℕ
  /-- Tax on colors going to a higher slope. -/
  tax : S → ℝ

/-- Toll at a finite prime: ordinary (possibly cutoff 0), or marked. -/
inductive Toll (S : OpenSubgroup (AbsGal ℚ))
| ordinary (cutoff : ℕ)
| marked (mark : Mark S)

/-- Real modulation and toll data chosen after the initial probe data. -/
structure Modulation (S : OpenSubgroup (AbsGal ℚ)) extends Pulse where
  /-- Signed amplitude on colors; occupied if nonzero. -/
  b : S → ℝ
  toll : Nat.Primes → Toll S

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
