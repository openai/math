module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seasons
public import OAI.NumberTheory.Langlands.Law.Port
public import OAI.NumberTheory.Langlands.ActionA.Internal
import OAI.NumberTheory.Langlands.RawTransfer
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Step realizability -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seasons
open Heart Law Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {H : I → Heart}
    {N : Ac.{0}} [Tensor N]
    [Serre.Available.{0}]
    (w : Seasons U H N)
    {n : ℕ}

local notation "P" => plan U H

lemma read (p : Fmt (P).cat (Fin n)) (r : Raw P (Fin n)) (e : r.top.Iso p)
    (q : Fmt N (Fin n)) :
    Tendsto (fun i => (len _).rk (Fmt.pair (w.t i).toBiAF (r.val i) q)) U.f
      (𝓝 ((len _).rk (Fmt.pair w.stage.toBiAF p q))) := by
  rw [← (len _).rk_epic_seq (w.stage.iso e.src (Fmt.Iso.refl q).src).hom_epic,
    ← Fmt.pair_iso, (len _).rk_seq_monic _ (IsoA.hom_monic _)]
  have h : Fmt.pair w.stage.toBiAF r.top q =
      (P).map _ _ (fun i => Fmt.pair (w.t i).toBiAF (r.val i) q) := by
    unfold Fmt.pair
    rw [(P).map_finset_sum]
    exact Finset.sum_congr rfl fun _ _ => w.stage_map ..
  rw [h]
  exact (U.ranked_transfers _).rk ..

variable [Abel N] [Measured N] [TensorMeasured N] [PortCriterion]
    (h : ∀ i, (w.t i).IsRealizable)
include h

lemma admissible (p : Fmt (P).cat (Fin n)) :
    AdmissiblePort N (len _ p.src) (len _ p.tgt) (fun q => (len _).rk (Fmt.pair w.stage.toBiAF p q)) := by
  obtain ⟨r,⟨e⟩⟩ := Raw.exists_iso p
  rw [(len _).iso e.src,(len _).iso e.tgt]
  refine isClosed_closure.mem_of_tendsto
    ((U.ranked_transfers _ r.src).prodMk_nhds ((U.ranked_transfers _ r.tgt).prodMk_nhds
      (tendsto_pi_nhds.mpr (w.read p r e.symm)))) (.of_forall fun i => ?_)
  have g := PortCriterion.admissible (h i) (r.val i)
  simp only [ActionA.law_mass] at g
  exact g

public lemma realizable : w.stage.IsRealizable := by
  refine (PortCriterion.of_endo _ _ (len _).respectsSplit ?_).realizable
  intro x n f
  rw [(len _).rk_aid]
  exact w.admissible h ⟨_,_,f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Seasons
