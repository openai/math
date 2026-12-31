module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.Cabinet

/-!
# Every passive short exact sequence of a rank viewer splits after slots,
even using a prescribed bank for this splitting.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress

open scoped Ac
open LatticeModifications

variable {K : Ac.{0}} [Tensor K] {Ω : Store.{0}} {B : ChartBook Ω}
    {S : WireSys K} {M : PackOn B K} (d : RankDress S M)
    {X Y : d.m.cat} {b} (bank : Ω.Bank b)

include bank in
theorem cabinet_split {f : Mor X Y} (h : f.Epic) :
    ∃ i, B.loc i ≤ b ∧ (d.jewelPack.bat i ◁ₐ f).SplitEpi := by
  obtain ⟨g,hg⟩ := d.console.sound.split _ (d.console.scales.exact.map_epic h)
  obtain ⟨m,hm⟩ := bank
  let s := d.console.w.stored
  obtain ⟨i,hi,k,hk⟩ := (d.cabinet_dances.arrow_support_iff d.cabinet_full ⟨m,hm⟩ _).mp
    ((s.supports_move m g).mono hm)
  refine ⟨i,hi,k,d.cabinet.spin_faithful i ?_⟩
  erw [d.cabinet.spin_seq, hk, d.case_passive, d.cabinet.spin_aid,
    ← s.move_passive m f, ← s.move_seq, hg, s.move_aid]

end OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
