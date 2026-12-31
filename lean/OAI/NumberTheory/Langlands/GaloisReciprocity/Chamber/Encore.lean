module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Choir.Aria

/-! Remaining kinetic chamber goals after fees. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

variable [Gr.VelocityKit]

namespace Gala

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {z : Choir m s ι} {j : I → ℕ} {b : I → Bins} (a : Gala z j b)

structure Dry : Prop where
  tuned {X : Crumb} {w} (fit : X.mass < w) :
    (a.dry fit).voice.Tuned m.d
  row {X : Crumb} {w} (fit : X.mass < w) (k : ι) :
    (a.dry fit).voice.Row k (z.dRow j X)
  col {X : Crumb} {w} (fit : X.mass < w) (k : ι) :
    (a.dry fit).voice.Column k (z.dKick j X)
  hidden {X : Crumb} {w} (fit : X.mass < w) :
    (a.dry fit).voice.Hidden

structure Wet : Prop where
  tuned {X : Crumb} {w} (fit : X.mass < w) {W : Window} (live : W.p ∈ z.S) :
    (a.wet live fit).voice.Tuned m.d
  row {X : Crumb} {w} (fit : X.mass < w) {W : Window} (live : W.p ∈ z.S)
      (k : ι) (l : ℤ) :
    (a.wet live fit).voice.Row k (z.wRow j X W (fun _ => l))
  cycle {X : Crumb} {w} (fit : X.mass < w) {W : Window} (live : W.p ∈ z.S)
      (k : ι) (l : ℤ) :
    (a.wet live fit).voice.out
      ((z.wet j X W).b.row k (z.wRow j X W (fun _ => l + m.period z.n))) =
    (a.wet live fit).voice.out
      ((z.wet j X W).b.row k (z.wRow j X W (fun _ => l)))

end Gala

/-- Choose a center and bins so dry and wet kinetic laws hold. -/
def Encore : Prop :=
  ∀ {I : Type} {U : UFrame I}
    {E : Type} [Field E] [NumberField E]
    {m : Modem E} {s : Frame U}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : Choir m s ι),
    2 * z.n ≤ Fintype.card ι →
    Bake s z.g z.sky → ∃ j b, ∃ a : Gala z j b, a.Dry ∧ a.Wet

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

