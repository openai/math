module

public import OAI.NumberTheory.Langlands.BandDefs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Single markers for Jensen experiments

A high marker: order u on one interval at one label.
Occurs e.g. in Paper 7 sparse layouts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

/-- One high marker. -/
@[ext]
structure Marker (G : Type*) where
  label : G
  left : ℝ
  right : ℝ
  order : ℝ
  pos : left < right
  short : right - left ≤ 1 / 10
  order_pos : 0 < order

namespace Marker

variable {G : Type*} (m : Marker G)

def band : Band G := Band.one m.label m.left m.right

def mass : ℝ := m.order * ((m.right - m.left) / Nat.card G)

/-- Share in a width H. -/
def share (H : ℝ) : ℝ := m.mass / H

variable [Mul G]

/-- Shift by slope subtraction and left action. Use a = d log p. -/
def shift (a : ℝ) (g : G) : Marker G where
  label := g * m.label
  left := m.left - a
  right := m.right - a
  order := m.order
  pos := sub_lt_sub_right m.pos _
  short := by linarith [m.short]
  order_pos := m.order_pos

variable (a : ℝ) (g : G)

@[simp] lemma label_shift : (m.shift a g).label = g * m.label := rfl
@[simp] lemma left_shift : (m.shift a g).left = m.left - a := rfl
@[simp] lemma right_shift : (m.shift a g).right = m.right - a := rfl
@[simp] lemma order_shift : (m.shift a g).order = m.order := rfl

@[simp] lemma mass_shift : (m.shift a g).mass = m.mass := by simp [mass]

@[simp] lemma share_shift (H : ℝ) : (m.shift a g).share H = m.share H := by simp [share]

end Marker

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
