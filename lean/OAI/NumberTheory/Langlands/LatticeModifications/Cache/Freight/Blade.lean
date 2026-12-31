module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Basin
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Hardy

/-! Basin criterion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}


open Tide Stereo

private theorem keel {M : Machine I} {s : PIT.Station I} {L : Lamps M}
    {A B} (l : Peeler s L A B) (r : Peeler s L B A)
    (ne : (s.onSlots B).F.Nonempty) (g : ∀ i, (L i).Good) (b : Bright L) :
    Keel s L A B := by
  have o : Oar s L A B := ⟨l.sep, l.cover, ne, l.solo, g, fun h =>
    trim b (r.cal.choose_spec.hasRoom h)⟩
  refine ⟨l, fun e f h _ k => ?_⟩
  have s := e.toShoal.staysSlots
  have t := f.toShoal.staysSlots
  exact ⟨k.wr o s t h, k.wl o s t h⟩

theorem blade {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} (h : Ready U p s t m) :
    Basin (m.station U t.face) (x.lamp m) {t.x} {t.y} := by
  have b : Bright (x.lamp m) := h.xy.age.choose_spec.lamp
  have g := fun i => (h.xy.age.choose_spec.lamp i).toGood
  refine ⟨b, keel h.leftPeeler h.rightPeeler ?_ g b, keel h.rightPeeler h.leftPeeler ?_ g b⟩
  · change (t.face.onSlots {t.y}).Nonempty; exact h.good.fy.symm ▸ h.r.age.choose_spec.nonempty
  · change (t.face.onSlots {t.x}).Nonempty; exact h.good.fx.symm ▸ h.l.age.choose_spec.nonempty

