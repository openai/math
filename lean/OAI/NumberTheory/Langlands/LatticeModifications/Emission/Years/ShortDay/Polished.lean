module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Keystone
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.ShortDay.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.HandLaw.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# Short day polishing (compare `Peak`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT _root_.Filter

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {d : Deck U} {F : Face} {m : T.Records}
namespace ShortDay
variable (h : x.ShortDay U p s d F m)
include h

theorem sheen [Serre.Available.{0}] [Bare.Hand] [OpenWater] [Bare.HandLaw]
    [Upper.Theorem] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw] [SwitchgearAPI] :
    ((x.stage U).bill F m).Polished F.cone (F.light s) ∧
    Nonempty (((x.stage U).bill F m).test.Pencil (F.degrees s) (F.window F)) := by
  obtain ⟨_,v⟩ := h.available (Face.daylot_ok (A := F) fun _ => id)
  refine ⟨?_, ⟨(h.calibrated v).pencil⟩⟩
  have ke := Bare.HandLaw.kept (w := (x.edict m U F).toWharf) (v := x.viewer m)
    h.dock h.keystone
  have sb : ((x.stage U).bill F m).Stocked (F.light s) :=
    ⟨h.setup,h.basic,h.rise,ke.ready.verified _ rfl,
      h.renewal.rich h.basic (Upper.Theorem.good ke.flat)⟩
  apply SwitchgearAPI.clearView h.clearView h.exterior
  exact sb.production (h.calibrated v).pencil F.window_enters F.window_covers

end ShortDay
end Emission.Years
end OAI.NumberTheory.Langlands.LatticeModifications
