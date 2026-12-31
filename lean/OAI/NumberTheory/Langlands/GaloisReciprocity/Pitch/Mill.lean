module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Mantle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.CinemaAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Spools
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Marginal
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Octave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.View.Good

/-!
# Single-scale setup for Bake

We isolate just the inputs to the argument at one index, `Mill.Valid`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

structure Mill (R : Arith) (E : Base) (g : Geo) (κ : Skyview g) (j : ℕ) where
  k : Seat R g.K
  M : MountOp g.S R
  D : LowDeck k M g.F
  Q : Spools k M E

namespace Mill

variable (o : Mill R E g κ j)

structure Valid [R.Coherent] (C : ℝ) : Prop where
  seat : o.k.Laws
  use (p) : p ∈ o.k.t.uses
  panes : o.k.PaneLaw
  span : g.C.FiniteSpan
  mount : o.M.Valid
  deck : o.D.Good
  mantle : o.D.Mantle
  spools : o.Q.Valid
  sound : g.F.Sound
  sky : κ.Sound
  views : κ.Views o.D
  titles : HasTitles g o.k o.M
  regular (b : Pitch.Box) : (g.box .low b).Regular
  energy (b : Pitch.Box) : (g.box .low b).energy ≤ C * formatCost b

@[instance_reducible]
def view (A : Alphabet) : Gr.View E := ⟨o.Q.spin A, octave j, octave_pos j⟩

abbrev shape (g : Geo) (j) (X : Pitch.Box) := g.box .low (physical j X)
abbrev day (g : Geo) (j) (X : Pitch.Box) := g.scene (shape g j X)
abbrev night (κ : Skyview g) (j) (X : Pitch.Box) (W) := (κ W (physical j X)).scene

/-- Dry port. -/
def dry (w) (X) (x : (day g j X).Cut A) : (o.view A).Cut w :=
  o.Q.dry A (octave j * w) (o.D.read x (octave j * w))

abbrev Print (w) (X) (W) := (κ W (physical j X)).Print o.D W (octave j * w)

open Classical in
/-- Wet port. -/
def wet (w) (X) (W) (x : (night κ j X W).Cut A) :
    (o.view A).Win w W.p W.a W.b :=
  if h : Nonempty (o.Print w X W) then
    o.Q.wet A _ _ _ _ (h.some.send x)
  else ⊥

/-- Box as it will be spelled on the Gr side. -/
abbrev wide (X : Pitch.Box) : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box 0.54 :=
  X.relax (by norm_num [bandwidth])

lemma plus (h : X.mass < w) : 0 ≤ octave j * w :=
  (mul_pos (octave_pos j) (X.mass_pos.trans h)).le

lemma fits (g : Geo) (j) (h : X.mass < w) :
    (shape g j X).thick.mass < octave j * w := by
  rw [show (shape g j X).thick = (physical j X).profile from rfl,
    Box.mass_profile, physical_mass]
  exact mul_lt_mul_of_pos_left h (octave_pos _)


variable {o}
namespace Valid

variable [R.Coherent] {C : ℝ} (s : o.Valid C)
include s

lemma good (A) : (o.view A).Good := by
  have h := s.spools.spindle A
  exact ⟨h.pos,h.shaft,fun hw =>
    ⟨(h.holds hw).toValid,fun {_} _ => (h.holds hw).active (mem_univ _),
      fun {_ _} _ _ => (h.holds hw).refine (mem_univ _) (mem_univ _),
      (h.holds hw).increment⟩, fun hp _ => h.push hp (mem_univ _)⟩

lemma printing (hw : X.mass < w) (hp : g.K.good W.p) :
    ∃ F : o.Print w X W, ∀ {B} (x : (night κ j X W).Cut B),
      o.wet w X W x = o.Q.wet B _ _ _ _ (F.send x) := by
  have h : Nonempty (o.Print w X W) := s.views _ hp _ (fits g j hw)
  exact ⟨h.some, fun _ => dite_eq_left h⟩

end Valid
end Mill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
