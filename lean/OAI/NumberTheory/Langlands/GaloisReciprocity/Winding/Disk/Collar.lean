module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Compact-support maximum principle for classical WPSH values

A collar sign reduces to a positive set confined to a compact subset
of the open domain in the line.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open BLine Topology Set Filter
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]
         {U V : Set (BLine K)} {f : K → ℝ} {c : ℝ} {z : K}

private lemma no_island (ho : IsOpen V) (hk : IsCompact V) : ¬ V.Nonempty := by
  intro hne
  have hu : UpperSemicontinuousOn BLine.rad V := by
    intro x _
    refine UpperSemicontinuousAt.upperSemicontinuousWithinAt V ?_
    intro r hr
    obtain ⟨a,ha⟩ := exists_eval_lt hr
    filter_upwards [(continuous_eval a).continuousAt (Iio_mem_nhds ha)]
      with y hy using (y.rad_le a).trans_lt hy
  obtain ⟨x,hx,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hk hu
  obtain ⟨d,hd,h⟩ := exists_vertex (ho.mem_nhds hx)
  exact h.not_ge (hm hd)

lemma collar (ho : IsOpen U) (hk : IsCompact V) (hvu : V ⊆ U) (hz : pt z ∈ U)
    (hf : WPSHOn U f) (hs : ∀ z, pt z ∈ U → c < f z → pt z ∈ V) : f z ≤ c := by
  obtain ⟨C,hC,hv,hcu⟩ := exists_compact_between hk ho hvu
  by_contra! hp
  apply hp.not_ge
  rw [← (hf _ hz).extend_pt]
  refine max_principle (B := U \ V) hC ?_ ?_
    (fun x hx => (hf x (hcu hx)).upper)
    (fun x hx => (hf x (hcu hx.1)).strong_max)
    ?_ _ (interior_subset (hv (hs z hz hp)))
  · exact fun x hx => hv (by_contra fun hn => hx.2 ⟨hcu hx.1,hn⟩)
  · exact fun S hS h => no_island hS.isOpen (hC.of_isClosed_subset hS.isClosed
      fun _ hx => (h hx).1)
  · intro x hx
    apply (hf _ hx.1).boundedAt.extend_le
    filter_upwards [x.tendsto_pt_cn ((ho.sdiff hk.isClosed).mem_nhds hx)] with w hw
    exact le_of_not_gt fun hp => hw.2 (hs w hw.1 hp)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
