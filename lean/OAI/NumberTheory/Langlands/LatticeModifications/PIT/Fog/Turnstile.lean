module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Mobile
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Strict
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
Comparing gaps via a mono test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace Fog

open Filter
open scoped Ac Topology

variable {I : Type} [Serre.Available.{0}] (g : Fog I)
    {x y : g.world}

theorem price_right (u v : Sb x) :
    g.ν (u.defect v) = g.ν (u.incl.pull v).quot := by
  have h := g.ν_iso (u.incl ≫ₐ v.proj).quotKerIsoRange
  rw [Mor.range_seq,Mor.ker_seq,Sb.range_incl,Sb.ker_proj] at h
  exact h.symm

theorem depth_defect (u v : Sb x) (d : (g.depth _).push u ≤ v) :
    g.depth (u.defect v) = 0 := by
  let w := v.proj.push u
  change g.depth w.obj = 0
  rw [← w.incl_monic.cancel, Mor.zero_seq, ← natural,
    ← Mor.range_le_ker_iff,w.range_incl]
  unfold w
  rw [Mor.push_le_iff, ← Mor.ker_seq,natural, Mor.ker_seq,Mor.push_le_iff.symm,v.ker_proj]
  exact d

theorem epi_test (f : Mor x y) (u v : Sb x) (w t : Sb y)
    (s : f.push u ≤ w) (m : u ⊓ f.pull t ≤ v)
    (d : (g.depth _).push w ≤ t) (fin : g.Finite (w.defect t))
    (p : g.ν (w.defect t) ≤ g.ν (u.defect v)) :
    w ≤ t ⊔ f.push u := by
  have e : g.ν (w.defect t) ≤ g.ν (t.proj.push (f.push u)).obj := by
    apply p.trans
    have h := g.ν_iso (u.incl ≫ₐ f ≫ₐ t.proj).quotKerIsoRange
    rw [Mor.range_seq,Mor.ker_seq,Sb.range_incl,Mor.ker_seq,Sb.ker_proj,Mor.seq_push] at h
    rw [price_right,← h]
    refine g.ν_epic (Sb.quotOfLE_epic ?_)
    have k : u.incl.pull u = ⊤ := top_unique (by
      rw [← Mor.push_le_iff,Mor.push_top,Sb.range_incl])
    simpa only [Mor.pull_inf,k,top_inf_eq] using u.incl.pull_mono m
  have r := g.eq_of_ν (t.proj.push_mono s) (g.depth_defect w t d) fin e
  simpa only [Mor.pull_push,Sb.ker_proj, sup_comm] using
    Mor.push_le_iff.mp r.ge

variable {X Y : ∀ i, g.C i}

theorem defect_price {U V : ∀ i, Sb (X i)} {p}
    (h : Tendsto (g.cost fun i => (U i).defect (V i)) g.U.f (𝓝 p)) :
    g.ν ((g.fuse.cut U).defect (g.fuse.cut V)) = ENNReal.ofReal p := by
  rw [ν_cut_defect]
  exact tendsto_nhds_unique (g.tendsto_cost _) (ENNReal.tendsto_ofReal h)

/-- A morphism consumes price by its image; mono plus price dominance
ensures the epi test. -/
theorem turnstile (f : ∀ i, Mor (X i) (Y i))
    (U V : ∀ i, Sb (X i)) (W T : ∀ i, Sb (Y i))
    (s : g.Blur (fun i => (f i).push (U i)) W)
    (m : g.Blur (fun i => U i ⊓ (f i).pull (T i)) V)
    (d : g.Blur (fun i => ((g.p i).depth _).push (W i)) T)
    {p q} (hp : Tendsto (g.cost fun i => (U i).defect (V i)) g.U.f (𝓝 p))
    (hq : Tendsto (g.cost fun i => (W i).defect (T i)) g.U.f (𝓝 q))
    (le : q ≤ p) :
    g.Blur W (fun i => T i ⊔ (f i).push (U i)) := by
  rw [blur_iff] at *
  rw [Fuse.cut_push] at s d
  rw [Fuse.cut_inf,Fuse.cut_pull] at m
  rw [Fuse.cut_sup,Fuse.cut_push]
  apply g.epi_test _ _ _ _ _ s m
  · rw [depth_obj]; exact d
  · rw [Finite,g.defect_price hq]; exact ENNReal.ofReal_ne_top
  · rw [g.defect_price hp,g.defect_price hq]; exact ENNReal.ofReal_le_ofReal le

end Fog

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
