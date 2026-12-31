module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip.Position
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Dolly
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
# Two special shapes of position
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

variable {s : Siting W} {n : Records s} {H : ℝ}

lemma Prepared.visit {d : Deck Rush.frame}
    (h : Prepared s d n) (w : Warranty s) (c : d.Covers s.G) (hw : Eligible s H) :
    ∃ v : Visit s, ∀ f, v.foyerAt f = position s w f d n H :=
  let a := h.arena w s.ready.cove.ne c hw
  ⟨⟨d, n, H, a.wide, a.act, w⟩, fun _ => rfl⟩

lemma Prepared.dolly {a : Supply.Card Rush.frame}
    (h : Prepared s {a} n) (w : Warranty s) {f : Face}
    (c : f ⊆ a.shape) (hw : Eligible s H) :
    ∃ z : Dolly s f, z.foyer = position s w f {a} n H := by
  obtain ⟨v,rfl⟩ := hw
  have ha := Finset.mem_singleton_self a
  refine ⟨⟨w, ⟨a.shape, a.tempo, a.name, n⟩, v.H, v.wide, ?_⟩, rfl⟩
  exact Theme.Patch.fits ⟨c, h.under.sub a ha⟩ (h.under.valid.tempo a ha) h.ok

end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip
