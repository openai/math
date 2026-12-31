module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Pavilion
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Pressing
import OAI.NumberTheory.Langlands.LatticeModifications.OasisDawn

/-!
# Alignment of station prices on ordinary marks
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply Lander Stereo PIT

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {I : Type} {U : UFrame I} {q : Fuel}

lemma Lander.Deposited.price_sticker {s : Theme I} {a : s.Patch} {m : s.Records}
    {d : Deck U} {y} {T : I → Terrain l y} {f : Face} {k : Sticker I}
    (v : d.Valid) (ok : a.OK d m)
    (dep : Deposited d q (fun i => (T i).sched))
    (fu : a.Fueled U q (fun i => (T i).sched))
    (dim : q.d = S.clock.totalDim)
    (mark : OrdMark (m.station U f) k.fare k.bag k.mark) :
    ∀ᶠ i in U.f, (m.station U f).unit k.mark i =
      q.ribbon (k.word m.tray i) * (T i).unit q.gears (k.word m.tray i) := by
  filter_upwards [ok.tray, card_match_unit fu ok, dep.aligned, mark.allowed.valid, mark.allowed.fits,
    mark.marked, mark.plain, mark.width.current, mark.width.le]
    with i tr card al sub fit marked plain sup le
  have sub' : k.bag i ⊆ (d.tray i).kit.tokens := tr ▸ sub
  have marked' : (d.tray i).kit.Marked (k.bag i) (k.mark i) := tr ▸ marked.1
  have slots := Badges.slots_of_width mark.white (plain.face fit sup) (le.trans plain.lower)
  have mask := plain.badges (v.tray_names i) sub'
  unfold Sticker.word
  rw [tr,plain.base,Terrain.unit_withZoom]
  exact (card _ (marked'.subset.trans sub')).trans
    (((al.sorted.marked marked' mask (slots.trans marked.2.symm)).symm.trans (al.unit dim mask)))

namespace Oasis

lemma Well.Licensed.meter [SprintKit] {a : S.QuakeShape} {s : Script} {D : Daylight S}
    {g : Dial l a} {x : Well l a U s} {ask} (h : x.Licensed D ask g)
    (dim : q.d = S.clock.totalDim)
    (fu : Theme.Patch.Fueled (S := s.theme I) (ask ∘ x.T) U q (fun i => (x.T i).sched)) :
    x.Meter q := by
  have good := h.pass.approval.good
  have := good.panels
  have pos : 0 < q.d := by
    rw [dim]; exact Finset.sum_pos (fun _ _ => good.dim _) Finset.univ_nonempty
  obtain ⟨_,v,_,rows⟩ := h.pass.under
  have dep := Deposited.of_season pos (rows _ (v.valid.first_mem v.nonempty)) v
  exact fun {_ _} hk => dep.price_sticker v.valid h.ok fu dim hk.toOrdMark

end Oasis
end OAI.NumberTheory.Langlands.LatticeModifications
