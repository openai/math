module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPair
public import OAI.NumberTheory.Langlands.LatticeModifications.Transpose
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
import OAI.NumberTheory.Langlands.LatticeModifications.MatricesSwing

/-! # Invariance under rational translations -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space Corr

public theorem markActionLaws
    (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
    (n : ℕ) (E : Type) [Finite E] [BM (Space k)] [Biv (Space k)]
    [PairProper p k n E] [JetAcyclic p k n E] : MarkActionLaws p k n E where
  proper := PairProper.proper
  translate := by
    intro σ j u v α
    let l := 2 * (u.length + v.length) + 1
    have hu : JetReaches l u := by unfold JetReaches; exact_mod_cast show _ ≤ l by unfold l; omega
    have hv : JetReaches l v := by unfold JetReaches; exact_mod_cast show _ ≤ l by unfold l; omega
    let s := IsPullback.id_horiz (pair.fst p k u v)
    let a : chain p k u ⟶ isoJet p k n E l := {
      app x := isoJet.ofGauge l ((chain.src ..).app x) (J.point _ j)
      naturality := by intros; simp [J.point_map] }
    have e : a ≫ isoJet.src .. = 𝟙 _ ≫ chain.src .. :=
      Space.hom_ext fun _ _ => isoJet.src_ofGauge ..
    have eq : swingChain hu a e = chain.translate j u := by
      refine Space.hom_ext fun _ x => ?_
      rw [swingChain_app]
      exact isoJet.transport_ofGauge ..
    have eq' : swingPair hu hv s a e = pair.translate j u v := by
      apply pair.hom_ext
      · rw [swingPair_fst,eq]; rfl
      · rw [swingPair_snd]
        refine Space.hom_ext fun _ x => ?_
        rw [swingChain_app]
        exact isoJet.transport_ofGauge ..
    simpa only [eq,eq',Op.base_id] using base_swing hu hv s a e
      (JetAcyclic.acyclic (show 0 < l from Nat.succ_pos _)).src (pair.fst_proper ..).rep α

end OAI.NumberTheory.Langlands.LatticeModifications
