module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.DayAbacus
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryReceipt

/-!
# Wheel transfer on inventory enlargement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory PIT Supply Filter

variable {I : Type}

namespace Emission.Years

variable {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ}
variable {m n : T.Records} {F G : Face} {σ : Type} {L : Daylot σ}

abbrev colors (x : Years K T) (p : x.Buttons) (m : T.Records)
    (L : Daylot σ) (n : T.Records) :
    Forge.Revisions (x.spokes p m L) (x.machine n).R :=
  fun a => (x.spokes p n L a).allow

/-- Reprint. -/
def Floatwheel.shift (z : x.Floatwheel p m L) (n : T.Records) : x.Floatwheel p n L :=
  z.dye (Forge.pastels _ _) (colors x p m L n)

namespace Age

variable {U : UFrame I} {d d' : Deck U} {r : ℝ}
variable (a : x.Age U p s d F m) (b : x.Age U p s d' G n)
    (h : Theme.Records.Augment U F m G n r)
include a b h

theorem includes [Serre.Available.{0}] : (x.stage U).Includes F m G n :=
  h.includes a.stocks a.sound b.sound _ _

theorem tester :
    (Forge.fence (x.wharf m U F)).Includes
      (M := x.machine m) (R := (x.machine n).R) (Forge.fence (x.wharf n U G)) :=
  h.includes a.stocks a.sound b.sound _ _

theorem paints (c : σ) :
    (x.spokes p m L c).Paints (x.wharf m U F) (x.wharf n U G)
      (Forge.pastels _ _) (colors x p m L n c) := by
  refine Forge.Prints.paints ?_ (a.tester b h) fun _ => h.slots
  filter_upwards [a.stocks,a.sound,b.sound,h.enlarges] with i st old new inc
  intro k j B chip
  exact st.replicate _ _ old new inc B chip.legal

variable {z : x.Floatwheel p m L} (v : z.Ready U F)
include v

theorem shift (inc : L.Ok G s) :
    (z.shift n).Ready U G := by
  refine Floatwheel.Ready.of_ready b inc ?_ v.disj
  intro c
  exact (a.paints b h c).ready (v.deploy c).toReady

variable [Forge.DialLaw] [Finite σ]

theorem twin : z.ruler.reel.Twin U (M := x.machine m) (R := (x.machine n).R) (z.shift n).ruler.reel :=
  Forge.DialLaw.twin v a.basic (colors x p m L n) (a.tester b h).covers

end Age
end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
