module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Resonance
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Budget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Signal

/-!
# Targeted finite probe

Data to mark two colors with a transition near a target Weil element at q,
of positive geometric degree n. In particular a *single* open subgroup N
suffices to prescribe all needed incidence and trace values for transitions
at degree n. The pulse-dependent varying color refinement does not affect
the degree n formulas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open scoped ComplexConjugate
open Set Classical

/-- Weil elements of a specified geometric degree. -/
def Deg (q : Nat.Primes) (j : ℕ) (w : Gp q.val) : Prop :=
  (AbsGal.degree ℚ_[q.val] w).toAdd = -(j : ZHat)

/-- Target split transition. -/
structure Target (S : OpenSubgroup (AbsGal ℚ)) (q : Nat.Primes) where
  split : Split S q.val
  α : ClosureHom ℚ ℚ_[q.val]
  w : Gp q.val
  n : ℕ
  n_pos : 0 < n
  deg : Deg q n w
  l : ℕ
  l_pos : 0 < l
  N : OpenSubgroup (AbsGal ℚ)
  normal : N.toSubgroup.Normal
  le : N ≤ S
  outside : α.galMap w ∉ N

variable {S : OpenSubgroup (AbsGal ℚ)} {q : Nat.Primes}

namespace Target

open Langlands

variable (t : Target S q)

/-- Target mask element. -/
def σ : S := t.split.loc t.α t.w

/-- N viewed inside S. -/
def U : OpenSubgroup S := OpenSubgroup.comap S.subtypeₜ.toMonoidHom continuous_subtype_val t.N

/-- Coset for the target transition. -/
def Hit (h : S) : Prop := t.σ⁻¹ * h ∈ t.U

def mark : Mark S where
  N := t.N
  l := t.l
  n := t.n
  tax g := if g ∈ t.U then (q.val : ℝ)^t.n else 0

abbrev J := t.mark.J q

end Target

/-- Quadratic tax fraction. -/
def faint (ε : ℝ) : ℝ := ε^2 / (1 + ε^2)

/-- First-order transition fraction. -/
def glint (ε : ℝ) : ℝ := ε / (1 + ε^2)

namespace ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}

structure Viable (d : ProbeData ι S) (t : Target S q) : Prop where
  away : q.val ≠ ℓ
  no_chord (g : S) : ¬Chord g
  fixed : ∀ g ∈ t.U, d.Invar g
  wild (α) {w} : w ∈ t.J → w ∈ AbsGal.wild ℚ_[q.val] →
    ∀ i, (d.V i).ρ (t.split.loc α w) = 1
  char_J (α) {w} : w ∈ t.J → ∀ i, (d.V i).char (t.split.loc α w) = (d.V i).dim
  width (α) : d.Width (fun w : t.J => t.split.loc α w) t.l
  hit (α) {w} : Deg q t.n w → t.Hit (t.split.loc α w) → d.Transition 1 (t.split.loc α w)

def spark (d : ProbeData ι S) (t : Target S q) (i : d.I) (j : d.J) : ℂ :=
  (conj (d.x 1 i) * d.x t.σ i) * conj (conj (d.y 1 j) * d.y t.σ j)

structure Targeted (d : ProbeData ι S) (t : Target S q) (ε : ℝ) (m : Modulation S) :
    Prop where
  toll : m.toll q = .marked t.mark
  elsewhere (p) : p ≠ q → ∃ c, m.toll p = .ordinary c
  pos : 0 < m.mass
  tax : m.taxMass t.mark = m.mass * faint ε * q.val^t.n
  hit (α) {w} : Deg q t.n w → ∀ i j,
    d.r m i j (t.split.loc α w) = if t.Hit (t.split.loc α w) then
      m.mass * glint ε * d.spark t i j else 0

end ProbeData

/-- Ordinary-only or viable single-target modulation after all thresholds. -/
class Supply : Prop where
  ordinary {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
    {d : ProbeData ι S} (hd : d.Basic) (h : d.Fittable) (N : Nat.Primes → ℕ)
    {p : Pulse} (hp : p.Basic) :
    ∃ m : Modulation S, m.toPulse = p ∧ d.Prepared m N ∧
      (∀ q, ∃ c, m.toll q = .ordinary c) ∧ 0 < m.mass
  marked {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
    {d : ProbeData ι S} (hd : d.Basic) (h : d.Fittable)
    {q : Nat.Primes} {t : Target S q} (ht : d.Viable t) (N : Nat.Primes → ℕ)
    {ε : ℝ} (he : 0 < ε) {p : Pulse} (hp : p.Basic) :
    ∃ m : Modulation S, m.toPulse = p ∧ d.Prepared m N ∧ d.Targeted t ε m

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
