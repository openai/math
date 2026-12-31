module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Instrument
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene
public import OAI.NumberTheory.Langlands.UltraTits
public import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete

/-!
# Physical scene limit

A date is an instrument over one pitched stage. A calendar is an ultrafilter
family of dates, with word length tending to infinity. We use the pointed
ultralimit at identity bath and the radial transmission relation `Rep`
between physical scores and Tits directions there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open EN Noise Probability.Langlands.Cov Fwd

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Pitch _root_.Filter

def temper {ι : Type} [Fintype ι] [DecidableEq ι] (b : Ori) (P : Point ι) : Point ι :=
  match b with
  | .low => P
  | .high => P⁻¹

def season (b : Ori) (t : ℝ) : ℝ :=
  match b with
  | .low => t
  | .high => -t

structure Date (s : Setup E K) (υ : Type) [Fintype υ] extends Instrument s υ where
  pane : Type
  [finitePane : Fintype pane]
  T : Stage S pane A

variable {s : Setup E K} {υ ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

namespace Date

attribute [instance] finitePane

variable (d : Date s υ)

structure Valid : Prop where
  ready : d.Ready
  sound : d.T.Sound
  rank : d.T.rank = 1

abbrev Flag (ι : Type) [Fintype ι] := d.T.Flag (d.Lab ι)

def seat (l : ι → ℕ) (P : Point ι) : d.Flag ι := d.T.base (d.water l P)

/-- Single-wire price, using only one fresh register, as the weak-probe
strength is varied by a scalar passive profile. -/
def quote (level : ℕ) (b : Ori) (r : d.pane → d.Row) (t : ℝ) : ℝ :=
  let z := (d.C.embed (d.pal.scalar d.C.G level (season b t))).scale (temp d.W)
  d.T.cost z (fun j ↦ pivot d.C d.p b (r j)) +
    d.T.rank * z.pair (d.C.thermal (WordLab d.W) (pole d.W b))

/-- Joint price test (just cost of first direction, no static compensation). -/
def rate {n : ℕ} (l : ι → ℕ) (b : Ori) (r : d.pane → Fin n → d.Row)
    (e : Fin n ↪ ι) (P : Point ι) : ℝ :=
  d.T.cost (d.water l (temper b P)) (fun j ↦ d.sheet b (r j) e)

end Date

structure Calendar (s : Setup E K) (υ I : Type) [Fintype υ] where
  u : Ultrafilter I
  d : I → Date s υ

namespace Calendar

variable {I : Type} (c : Calendar s υ I)

structure Valid : Prop where
  large : Tendsto (fun i ↦ (c.d i).k) c.u atTop
  eventually : ∀ᶠ i in c.u, (c.d i).Valid

abbrev Pane := Σ i, (c.d i).pane

/-- Uniformly on all panes. -/
def all : Filter c.Pane := comap Sigma.fst c.u

theorem eventually_all {p : c.Pane → Prop} :
    (∀ᶠ a in c.all, p a) ↔ (∀ᶠ i in c.u, ∀ j, p ⟨i, j⟩) := by
  constructor
  · rintro ⟨t, ht, h⟩
    exact (show ∀ᶠ i in c.u, i ∈ t from ht).mono fun _ hi j ↦ h hi
  · exact fun h ↦ ⟨_, h, fun a ha ↦ ha a.2⟩

abbrev Row := ∀ a : c.Pane, (c.d a.1).Row

abbrev Film (ι : Type) [Fintype ι] := ∀ i, (c.d i).Flag ι

def reading (b : Ori) (r : c.Row) (w : Sensor ι) : c.Film ι :=
  fun i ↦ (c.d i).T.draw fun j ↦ (c.d i).read b (r ⟨i,j⟩) w

def quote (level : ℕ) (b : Ori) (r : c.Row) (i : I) (t : ℝ) : ℝ :=
  (c.d i).quote level b (fun j ↦ r ⟨i, j⟩) t

/-- Trace budget via price increments. -/
def Cap (level : ℕ) (b : Ori) (r : c.Row) : Prop :=
  ∀ t s : ℝ, 0 < t → t ≤ s → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in c.u, c.quote level b r i t - c.quote level b r i s ≤
      Real.exp (-2 * t) / 2 + ε

abbrev Space (l : ι → ℕ) := UltraLimit c.u 1 (fun i ↦ (c.d i).seat l 1)

theorem Valid.complete {c : Calendar s υ I} (hc : c.Valid) (l : ι → ℕ) :
    CompleteSpace (c.Space l) :=
  UltraLimit.completeSpace_of_ci ⟨_, hc.large⟩

/-- Physical endpoints transmitting to a Tits direction. -/
abbrev Rep {l : ι → ℕ} (f : c.Film ι) (ξ : Tits (c.Space l)) :=
  UltraLimit.TitsRep (fun i ↦ radialEnd (f i)) ξ

end Calendar

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
