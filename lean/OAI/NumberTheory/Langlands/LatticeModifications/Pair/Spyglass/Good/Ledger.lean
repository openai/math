module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spyglass.Good.SpyglassValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Shipment
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Shipment.Pass

/-!
# The enlarged stock may also be used for pairing

A good spyglass gives a waybill to the new station. So in particular
it permits upgrading a whole pairing session to use that station.
See `Waybill.session`, `.good` (use `Spyglass.Good.valid` to get
the new station's own goodness), `.result` (exact agreement;
for obtaining a result in the new session recall we want
the quoting credentials at the new station).
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spyglass

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {b : Base S} {s : Format} {D : TriCat.{0}}
  {x : Station b s} {go : AF b.cat.ac D.ac}

theorem Good.waybill {t : Spyglass x go} (h : t.Good) :
    Waybill x t.station go.untri.obj := by
  let g : Shipment x t.station go := {
    eqw := rfl
    u _ := IsoA.refl _
    loc := t.loc
    rel := AI.refl _
    read := t.read }
  refine Shipment.Good.waybill (g := g) ⟨h.scale, h.display, ?_⟩
  intro i a
  change _ ≫ₐ _ ≫ₐ (t.screen.view i).map (aid _) =
    aid _ ≫ₐ t.station.real.map ((tRight a).map (aid _)) ≫ₐ _
  erw [AF.map_aid, Mor.seq_aid, Mor.aid_seq, AF.map_aid, AF.map_aid, Mor.aid_seq]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spyglass
