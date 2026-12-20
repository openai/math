/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Energy
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station.Room
open NSA Growth Pas HX HX.Obj
set_option synthInstance.maxSize 4096

variable {z : Station} {g : Scale} {s : Slot} {p : HPrime} {e : ℕˢ}
variable (h : z.Room g s p e)
include h

local notation "φ" => z.vl s p e
local notation "E" => z.radY s p Mode.canon



lemma kernel (a) : (φ).ker ≤ ((φ).comp (E a)).ker := by
  rw [vl_ker]
  intro s' x hx
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  rw [Hom.mem_ker,Hom.comp_apply,← Hom.comp_apply (E a),
    z.radY_powY h.live h.hp z.valid_canon,Hom.comp_apply,← Hom.mem_ker,vl_ker]
  exact Hom.mem_range.mpr ⟨_,rfl⟩

def circle : RadialView (z.vault s p e) :=
  fun a => (φ).epiDesc _ (z.vl_surjective ..) (h.kernel a)

@[legal] theorem legal_circle : Legal h.circle := by unfold circle; legal

lemma through (a) : (h.circle a).comp φ = (φ).comp (E a) := by
  ext x; rw [circle, Hom.comp_apply,Hom.epiDesc_spec]

lemma slice_through (a b) : (h.circle.slice a b).comp φ = (φ).comp ((E).slice a b) := by
  ext x
  simp only [RadialView.slice, Hom.comp_apply,Hom.sub_apply,Hom.apply_sub]
  rw [← Hom.comp_apply, h.through,Hom.comp_apply,
    ← Hom.comp_apply (h.circle a), h.through,Hom.comp_apply]


lemma circle_on : h.circle.On s.a s.b where
  legal := h.legal_circle
  comp x y := right_epi (z.vl_surjective s p e) (by
    rw [Hom.comp_assoc,h.through,← Hom.comp_assoc,h.through,Hom.comp_assoc,h.model.hot.comp,h.through])
  left := right_epi (z.vl_surjective s p e) (by rw [h.through,h.model.hot.left]; ext; simp)
  right := right_epi (z.vl_surjective s p e) (by rw [h.through,h.model.hot.right]; simp)

lemma fired {X} (hx : SheetStable g X) :
    h.circle.Fired g (z.engrave s p e X) where
  fits := z.engrave_fits s e h.hp hx.fits
  split t a := by
    rw [z.cut_engrave _ _ h.hp,etch,← Hom.image_comp,h.through, Hom.image_comp]
    exact LeAt.trans (.of_le ((φ).image_mono (h.model.cut ..)))
      (h.inclusion ((hx.stable t).split a))
