module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Nest

/-!
# Scenes seen in an aperture

Width-independent.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

/-- Window in *emitter* coordinates. -/
structure Window where
  p : Nat.Primes
  a : ℝ
  b : ℝ
  lt : a < b

def Window.len (w : Window) : ℝ := w.b - w.a

lemma Window.pos (w : Window) : 0 < w.len := sub_pos.mpr w.lt

/-- Mesh tags eventually constant (both tails together). -/
def Pixel.FiniteSpan {K : Sky} (c : Pixel K) : Prop :=
  ∃ (L : ℝ) (a : c.Addr), ∀ z : K.Z, L < |z.1.toAdd| → c.tag z = a

/-- Addresses through all pitches. -/
abbrev Ray (g : Geo) := ℤ → g.Addr

variable {g : Geo}

/-- Input indexed relative to pitch `0`, view at pitch `i`. -/
def rebase (i : ℤ) (τ : Ray g) : Ray g :=
  fun j => τ (j-i)

/-- A true ray in physical coordinates. -/
def TrueAt (p : Nat.Primes) (a : Arc) (τ : Ray g) : Prop :=
  ∃ (z : g.K.Z) (k : g.K.G), z.1.toAdd ∈ a.region ∧
    ∀ j, g.C.tag (step g.K p k z j) = τ j

/-- Aperture at one box. -/
structure Aperture (g : Geo) (b : Box) where
  Pane : Type
  [finite : Fintype Pane]
  ray : Pane → Ray g
  scene : Scene g.S Pane
  beam : Beam (g.scene (g.box .low b)).toScreen scene.toScreen

attribute [instance] Aperture.finite

namespace Aperture
variable {b : Box} (a : Aperture g b) {A : Alphabet}

/-- Address at pitch `i`. -/
def addr (i : ℤ) (u : a.Pane) : g.Addr := a.ray u i

/-- Address tuple when the viewing box is itself at pitch `i`. -/
def rays (i : ℤ) (u : a.Pane) : Ray g := rebase i (a.ray u)

abbrev reduce : Beam g.F.board a.scene.toScreen :=
  a.beam.comp (g.F.reduce (g.box .low b))

abbrev stage (y : g.F.board.Flag A) : Stage g.S a.Pane A :=
  ⟨a.scene, a.reduce.flag y⟩

structure Sound (p : Nat.Primes) : Prop where
  sound : a.scene.Sound
  rank : a.scene.rank = 1
  populated : Nonempty a.Pane
  attested (u) : TrueAt p b.band (a.ray u)
  loc : (g.scene (g.box .low b)).Local a.scene (a.addr 0) a.beam
  rk_beam {A : Alphabet} (x : (g.scene (g.box .low b)).Cut A) :
    rk (a.beam.cut x) = rk x

end Aperture

/-- Physical aperture data for each window. -/
abbrev Skyview (g : Geo) := Window → ∀ b : Box, Aperture g b

def Skyview.Sound (k : Skyview g) : Prop :=
  ∀ w : Window, g.K.good w.p → ∀ b, (k w b).Sound w.p

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
