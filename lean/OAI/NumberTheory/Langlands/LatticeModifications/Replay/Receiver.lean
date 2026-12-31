module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Balcony
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Tests

/-! # One seat in a recording -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


abbrev Blend (R : Route) := Coals₀ (R.X 1)
abbrev Mask (E : R.LastEdge) := E.S ⟶ E.S
abbrev lengthR (R : Route) := (R.Q 0).sine R.f
abbrev band (R : Route) := (R.Q 0).Ioc R.f (R.f+1)

structure Receiver (F : Film E P h) (D : Ac.{0}) [Tensor D] [Abel D] [Measured D] where
  d : Balcony P D
  b : Spin h
  σ : h.Index
  pos (A : Blend R) : band R (E.L.obj A.val)

namespace Receiver

variable (r : Receiver F D)

abbrev lhs (A) := r.d.left (F.A r.σ A)
abbrev rhs := r.d.right F.B

abbrev G : AF R.D D := r.d.realize r.b r.σ

abbrev hit (V) := r.G (R.H V)
def play {U V} (f : U ⟶ V) : Mor (r.hit U) (r.hit V) :=
  r.G.map ((R.Q 0).Hmap R.f f)

def seat (A) : IsoA (r.hit (E.L.obj (A : Blend R).val)) (r.lhs A ⊗ₒ r.rhs) :=
  r.d.seat r.b (fun _ => r.σ) F A (r.pos A) () ()

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
