module
public import OAI.NumberTheory.Langlands.Depths.Aperture.ApertureWide
public import OAI.NumberTheory.Langlands.DG.Db.IntegerVehicle
import OAI.NumberTheory.Langlands.Wires.ApertureTrim
import OAI.NumberTheory.Langlands.Cuts.WindowShort

/-! Short lifting after a change of aperture. -/

public section
namespace OAI.NumberTheory.Langlands.Wires
open DG Depths _root_.CategoryTheory
open scoped Ac

variable {N C : Ac.{0}} [Abel C] [Depths C] [Measured C] [QLinear C] [Db.Law]
  (W : Wires N C) [W.Rich] {w v : {x : ℝ // 0 < x}}

local notation "A" => Aperture C w
local notation "B" => Aperture C v
local notation "P" => Db.price B
local notation "p" => (-1/2 : ℝ)

theorem aperture_lift (h : w ≤ v) {Y : (Db B).Obj}
    (y : (Db.drive _ (Aperture.widen_exact C h)).h.essImage Y)
    (X : N) {s : ℝ} (hs : 0 ≤ s) (sw : s ≤ w) (wv : (w : ℝ) + s ≤ v)
    (M : B) (hM : ∃ g : Mor (W.pane (sw.trans h) X) M, g.Epic)
    (a : Mor (Db.unit B M) ((P).H p Y)) :
    ∃ f : (Db.unit B M).val ⟶ Y,
      ((P).Hiso p _).hom ≫ₐ (P).Hmap p f = a := by
  let F := Db.driveEnh _ (Aperture.widen_exact C h)
  have L : (Db.price A).PortLink p (P).toCuts p F.h :=
    Db.port_realize ((Aperture.widen_full C h).seq (Db.unit_equiv _).full)
      ((Aperture.widen_faithful C h).seq (Db.unit_equiv _).faithful) (Db.vehicleEnh_up ..)
  obtain ⟨Z, ⟨e⟩⟩ := y
  let i := (DMap.hMk F).symm.app Z ≪≫ e
  let j := (eqToIso (Db.driveEnh_up _ (Aperture.widen_exact C h))).app (W.aperture w X)
  obtain ⟨f, hf⟩ := L.short_lift W (w := v) (Db.unit_exact B) X hs sw wv h
    _ (W.aperture_detector w X) j M hM Z (a ≫ₐ (P).Hmap p i.inv)
  refine ⟨f ≫ i.hom, ?_⟩
  rw [Cuts.Hmap_comp, ← Mor.seq_assoc, hf, Mor.seq_assoc, ← Cuts.Hmap_comp,
    Iso.inv_hom_id, Cuts.Hmap_id, Mor.seq_aid]

end OAI.NumberTheory.Langlands.Wires
