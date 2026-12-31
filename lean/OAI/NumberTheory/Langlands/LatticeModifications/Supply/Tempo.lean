module

public import OAI.NumberTheory.Langlands.UFrame.Epoch
public import Mathlib.Data.Set.Countable

/-!
# Supply timing

Papers 4/5 (comparison-models, slow, transport). A speed (`Tempo`)
has two parts: design, then microscopic regime. Timing requirements
expressed at epochs so that nested speed or coefficient changes
can be described uniformly.

A design value (`Draft`) has size and a hierarchy of variance
controls for the dust fees. These may all be arbitrarily far separated.
`mainU` is one standard speed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

/-- Design value. -/
structure Draft where
  xs : List ℕ
  deriving Inhabited, DecidableEq

namespace Draft

instance : Countable Draft :=
  Function.Injective.countable (f := xs) (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

def get (d : Draft) (k : ℕ) : ℕ := (d.xs[k]?).getD 0

def n (d : Draft) : ℕ := d.get 0

/-- Inverse fee-size control, at ray size k. -/
def fee (d : Draft) (k : ℕ) : ℕ := d.get (2*k + 1)

/-- Number of dust increments, at ray size k. -/
def count (d : Draft) (k : ℕ) : ℕ := d.get (2*k + 2) + 1

def draw : ℕ → Ultrafilter (List ℕ)
  | 0 => pure []
  | n+1 => UFrame.omega.ultra.bind fun k => (draw n).map (k :: ·)

def frame : UFrame Draft :=
  ⟨UFrame.omega.ultra.bind fun n => (draw n).map (fun xs => ⟨n :: xs⟩)⟩

end Draft

abbrev MainIdx := Draft × ℕ
def mainU : UFrame MainIdx := Draft.frame.prod .omega

open Filter

variable {I : Type} {U : UFrame I}

/-- Timed quantity bracketed by epochs. Interval order on valid
ticks. `lo ≤ hi` understood as part of validity. -/
structure Tick (U : UFrame I) (X : Type) where
  seq : I → X
  lo : U.Epoch
  hi : U.Epoch

variable {X : Type}

instance [Inhabited X] : Inhabited (Tick U X) := ⟨default, ⊥, ⊤⟩

instance : LE (Tick U X) where
  le x y := x = y ∨ (x.hi ≤ y.lo ∧ x.lo ≤ y.lo ∧ x.hi ≤ y.hi)

instance : Preorder (Tick U X) where
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z (rfl | h) h'
    · exact h'
    rcases h' with rfl | h'
    · exact Or.inr h
    exact Or.inr ⟨h.1.trans h'.2.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

abbrev Design (U : UFrame I) := Tick U Draft
abbrev Regime (U : UFrame I) := Tick U ℕ

/-- Ordered, freely enlargable parameters. -/
structure Design.Valid (d : Design U) : Prop where
  le : d.lo ≤ d.hi
  frozen : d.hi.Frozen d.seq
  timing : ∃ e : ℕ → U.Epoch, Monotone e ∧ d.lo ≤ e 0 ∧ (∀ k, e k ≤ d.hi) ∧
    ∀ k, (e (k+1)).Frozen (fun i => (d.seq i).get k) ∧
      ∀ᶠ i in U.f, Tendsto (fun j => (d.seq j).get k) ((e k).inn i).f atTop

structure Regime.Valid (z : Regime U) : Prop where
  le : z.lo ≤ z.hi
  frozen : z.hi.Frozen z.seq
  fresh : ∀ᶠ i in U.f, Tendsto z.seq (z.lo.inn i).f atTop

structure Tempo (U : UFrame I) where
  design : Design U
  regime : Regime U
  deriving Inhabited

instance : LE (Tempo U) where
  le s t := s.design ≤ t.design ∧ s.regime ≤ t.regime

instance : Preorder (Tempo U) where
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩

structure Tempo.Valid (s : Tempo U) : Prop where
  design : s.design.Valid
  regime : s.regime.Valid
  separated : s.design.hi ≤ s.regime.lo

/-- Componentwise comparison at common frozen design scale.
These pairs allow a single step in a change of speed. -/
def Tempo.Step (s t : Tempo U) : Prop := s ≤ t ∧ t.design.hi ≤ s.regime.lo

def mainMid : mainU.Epoch where
  inn p := ⟨UFrame.omega.ultra.map (Prod.mk p.1)⟩
  eventually_iff {P} := by
    change (∀ᶠ d in Draft.frame.f, ∀ᶠ m in UFrame.omega.f, P (d,m)) ↔
      (∀ᶠ d in Draft.frame.f, ∀ᶠ _ in UFrame.omega.f, ∀ᶠ m in UFrame.omega.f, P (d,m))
    simp only [eventually_const]
  fixed := by
    let v (d : Draft) : UFrame MainIdx := ⟨UFrame.omega.ultra.map (Prod.mk d)⟩
    refine Eventually.of_forall fun p => ?_
    exact show ∀ᶠ _ in UFrame.omega.f, v p.1 = v p.1 from Eventually.of_forall fun _ => rfl

def mainTempo : Tempo mainU :=
  ⟨⟨Prod.fst, ⊥, mainMid⟩, ⟨Prod.snd, mainMid, ⊤⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
