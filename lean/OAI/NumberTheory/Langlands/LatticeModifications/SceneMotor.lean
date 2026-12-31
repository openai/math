module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flywheel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Knot.KnotRewind

/-! # Knot step powers a switch -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Supply

variable {I : Type} {M : Machine I}

variable {D ι T : Type} [AddCommGroup D] [CategoryTheory.SmallCategory T]
    {B : Playbill M D ι} {G : DG.Graph}
    {X : Punch B G T}

namespace Punch.Dot

variable (x : X.Dot)

abbrev patch (i) := (B.grove.grain (X.seeds.obj x.i).1).atom i

abbrev needle (a : Stamp M) (i) : Atom (M.N i) Grade :=
  ⟨deg (a.text i),a.aux i⟩

def crank (a : Stamp M) (E : Battery M) :
    Slipstream.Via M E (x.plate a).box (x.plate (a.overdrive E)).box :=
  fun i => Knot.step M i (needle a i) (E i) (x.patch i) (x.right.box i)

variable {x} {y : X.Dot}
theorem crank_sq [Knot.Tools] [Rollout.Tools] (a : Stamp M) (E : Battery M)
    (e : X.Edge x y) :
    Slipstream.Square (x.crank a E) (y.crank a E) (e.map a) (e.map (a.overdrive E)) := by
  intro i m
  cases e with
  | nav _ f => exact Knot.swap_ray M i (needle a i) (E i) _ ((X.ruler.reel.map f).val i m)
  | stroke e t =>
    exact Knot.swap_edge M i (needle a i) (E i)
      ((B.grove.shoot _ (X.seeds.map e)).val i) _

end Punch.Dot


def Punch.motor [Knot.Tools] [Rollout.Tools] (a E) : X.Flywheel a E where
  via x := x.crank a E
  cuts x i := Knot.step_rewinds M i (Dot.needle a i) (x.patch i) (x.right.box i) (E i)
  square e := Dot.crank_sq a E e

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT

theorem flywheelFactory [Knot.Tools] [Rollout.Tools] : FlywheelFactory where
  makes _ a E := ⟨Punch.motor a E⟩

end OAI.NumberTheory.Langlands.LatticeModifications
