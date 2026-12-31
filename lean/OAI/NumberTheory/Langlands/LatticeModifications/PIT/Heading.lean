module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.White

/-!
# Label geometry for PIT

Heading maps a width + yaw pair to a label. Yaws have an effective
cone. The open label cone must already imply "live", a status for positive
evaluation. In applications there can be further live labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

/-- Width-counting label data. -/
structure Heading (D ι : Type) where
  label : (Col → ℚ) → D → ι → ℚ
  cone : Lab ι
  eff : D → Prop
  live : (Col → ℚ) → D → Prop

variable {I D ι : Type}

namespace Heading
variable (h : Heading D ι)

def bright (F : Face) (x : Col → ℚ) (a : D) := F.White x ∧ h.eff a

def pos (x : Col → ℚ) (a : D) := h.cone.Pos (Lab.qr (h.label x a))

def lab (v : Entry I D) := h.label v.width v.yaw

def Live (v : Entry I D) := h.live v.width v.yaw

@[instance_reducible]
def ticket (I : Type) : Ticket I D ι := ⟨fun _ => True, h.lab, h.cone⟩

variable [AddCommGroup D]

def relax (a b : D) := h.eff (a - b)

structure Valid (F : Face) : Prop where
  finite : Finite ι
  zero : h.eff 0
  add {a b} : h.eff a → h.eff b → h.eff (a+b)
  label_add (x y a b) : h.label (x+y) (a+b) = h.label x a + h.label y b
  surj (z) : ∃ x a, F.supports x ∧ h.label x a = z
  live_of_pos {x a} : F.supports x → h.pos x a → h.live x a
  live_add {x a y b} : h.live x a → h.live y b → h.live (x+y) (a+b)
  bright {x a} : h.live x a → h.bright F x a

end Heading

/-- Trivial yaw. -/
abbrev Idle := Empty → ℚ

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
