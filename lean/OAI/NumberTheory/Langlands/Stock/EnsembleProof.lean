module

public import OAI.NumberTheory.Langlands.Stock.Ensemble
public import OAI.NumberTheory.Langlands.PortholeRealization
import OAI.NumberTheory.Langlands.WireSys.Preamp
import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpLever
import OAI.NumberTheory.Langlands.WireSys.Amplifier.ReplicaAmp
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.WireSys.OfCategory
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-! # Descent and opening on Console -/

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K H : Ac.{0}} [Tensor K] [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {S : Store.{0}} {B : ChartBook S} {m : TFun K H} {L : PackOn B K}
    (x : Console m L)

private theorem rank_bat (i) : x.w.rank (m (L.bat i)) = 1 :=
  (x.w.port.mass_eq _).symm.trans ((x.amp.base.mass_eq _).symm.trans (x.amp.small i))

private theorem tight [HasRealizations.{0}] : x.w.Tight m := by
  obtain ⟨D, _, _, F, p, e, -, -, he, -⟩ := (WireSys.ofCategory H).exists_porthole
  let A := x.amp.pre (e.inv he)
  have a : A.Full := x.full.pre (fun y => e.inv_surjective he y)
  have d : A.Dances (.id S) x.w.ctrl.storage := x.dances.pre _
  refine ⟨x.faithful, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨X, e⟩ := x.allSizes r hr
    exact ⟨X, (x.rank_eq _).trans ((WireSys.mass_ofCategory ..).symm.trans e)⟩
  · intro r t
    obtain ⟨i, rfl⟩ := B.exists_loc t
    exact ⟨_, rank_bat x i, _, WireSys.Amplifier.lever_handle a x.w.ctrl d i⟩
  · intro ι _ X Y f b bank hf
    obtain ⟨i, le, h⟩ := d.common_chart a bank
      (fun t => x.w.F.graphSb (f t))
      (fun t => (x.w.ctrl.supports_graph_iff ..).mpr (hf t))
    have size : len _ (x.w.F (tUnit H)) = len _ (x.w.F (m (L.bat i))) := by
      rw [x.w.len_eq, x.w.len_eq, rank_bat, x.rank_eq, len_tUnit]
    obtain ⟨u⟩ := x.sound.rich size
    obtain ⟨u, hu⟩ := x.w.stored.exists_iso (bank.sdiff (B.tiny i)) u
    have v := WireSys.Amplifier.lever_handle a x.w.ctrl d i
    refine ⟨L.bat i, u.trans v.iso, rank_bat x i,
      (hu.mono sdiff_le).seq (v.supports.mono le), fun t => ?_⟩
    have ht : x.w.stored.Supports (B.loc i) (f t) := by
      obtain ⟨p, e⟩ := h t
      apply (x.w.ctrl.supports_graph_iff ..).mp
      rw [← e]
      exact d.support i p
    erw [Active.openR_trans, Active.openR_of_commute _ u (ht.commute hu disjoint_sdiff_self_right)]
    change ∃ g, x.w.F.map g = A.release i (f t)
    obtain ⟨y, hy⟩ := WireSys.Amplifier.release_passive i (f t) (h t)
    exact AF.Faithful.exists_of_sub_graph x.faithful _ ((e.inv he) y) ((x.base_sub _).symm.trans hy)

private theorem dst {X} (U V : Sb (x.w.F X)) :
    dist U V = dist (x.w.port.tag U) (x.w.port.tag V) := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq]
  change _ = rk (U ⊔ V) / x.w.port.W - rk (U ⊓ V) / x.w.port.W
  rw [x.unit, div_one, div_one]

private theorem inert [(WireSys.ofCategory H).Attained] : x.w.Inert := by
  refine ⟨x.faithful, ?_⟩
  intro X p m n d
  obtain ⟨u, hu⟩ := x.dances.descend x.full d p
  refine ⟨u, ?_⟩
  rw [dst, dst x ((x.w.ctrl.run m).wireSb p), ← x.base_sub u]
  exact hu

public theorem ensemble [HasRealizations.{0}] : Ensemble where
  complete x := ⟨tight x, fun _ => inert x⟩

end OAI.NumberTheory.Langlands.Stock
