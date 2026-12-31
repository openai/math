module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Threshold
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Opening a gate after its last card

If admission is known on pads, trim any deck to its last card;
the inclusion, being cofinal, has an inverse with Passport.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply
set_option autoImplicit false

lemma threshold_of_pads
    {I : Type} {U : UFrame I} {S : Theme I}
    {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
    {D : Depot K} (l : D.BasicLaw)
    {A : S.Patch} {β : TempoBand U} {F G J : Face}
    (h : x.Ground β p s A G J)
    (sub : F ⊆ G) (slots : F.slots = G.slots) (ne : F.Nonempty)
    (adm : ∀ i, A.Fits β G J i →
      (D.Venue U x G i.data).P.Admits (orth F) (F.route G)) :
    D.Threshold x β p s A F G J := by
  refine ⟨h, sub, ne, ?_⟩
  intro d m over cov ok
  have full := h.age over ok h.ne cov
  refine ⟨sub, slots, (h.age over ok ne fun c hc ↦ sub.trans (cov c hc)).grown, full.grown, ?_⟩

  have last := over.valid.last_mem over.nonempty
  have card : {d.last} ⊆ d := Finset.singleton_subset_iff.mpr last
  have one := over.subset card (Finset.singleton_nonempty _)

  let i : S.Pad U := ⟨d.last.shape, d.last.tempo, d.last.name, A.write {d.last} m.plan⟩
  have on : A.OK {d.last} i.data := Theme.Patch.write_ok (ok.toOK.sub over.valid card)
  have fit : A.Fits β G J i :=
    Theme.Patch.fits ⟨cov _ last, over.sub _ last⟩ (over.all _ last) on
  have single := h.age one on h.ne (fun c hc ↦ cov _ (card hc))

  have inc : x.Incl U p s G i.data m 1 :=
    ⟨single.grown, full.grown,
      on.augments ok over.valid le_rfl rfl card (Agenda.Agree.refl _ _) one_pos
        (.of_factors (h.flux one.toUnder over.toUnder card))⟩
  have := l.base.incl_iso inc single full card
    ⟨_, Finset.mem_singleton_self _, fun _ hc ↦ (over.valid.le_last hc).1⟩
  exact (adm i fit).pull (fun _ hz ↦ (l.base.incl inc).inv.quotes hz)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
