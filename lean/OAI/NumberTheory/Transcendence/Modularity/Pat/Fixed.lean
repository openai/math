module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSmooth

/-!
# Finiteness for packets at fixed weight and open level
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Filter

lemma dsum_fixed_finite {ι R G : Type*} [CommRing R] [Group G]
    (P : ι → Rep R G) (K : Subgroup G)
    (h : Module.Finite R ((Rep.dsum P).Fixed K)) :
    {i | (P i).Fixed K ≠ ⊥}.Finite := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.iff_fg.mp h)
  change ∀ᶠ i in cofinite, (P i).Fixed K = ⊥
  have : ∀ᶠ i in cofinite, ∀ v : s, Rep.dsumProj P i v.val = 0 := by
    rw [eventually_all]
    intro v
    exact (DFinsupp.support v.val).finite_toSet.subset (fun _ => DFinsupp.mem_support_iff.mpr)
  refine this.mono fun i hi => le_bot_iff.mp fun x hx => ?_
  have le : (Rep.dsum P).Fixed K ≤ LinearMap.ker (Rep.dsumProj P i).toLinearMap := by
    rw [← hs, Submodule.span_le]
    exact fun v hv => hi ⟨v, hv⟩
  have hv : Rep.dsumProj P i (Rep.dsumIn P i x) = 0 := le ((Rep.dsumIn P i).mem_Fixed hx)
  rwa [Rep.dsumProj_In] at hv

lemma packets_fixed_finite [Packets] (m i : ℕ) (K : Subgroup GLAd)
    (hK : IsOpen (K : Set GLAd)) :
    {f : NF m | (Entry.mk m i f).gl.Fixed K ≠ ⊥}.Finite :=
  dsum_fixed_finite (A.twistedParts m i) K
    (((A.twistedDecomp_exists ..).adm_iff.mpr (Packets.twisted_adm _ _)).finite K hK)


end OAI.NumberTheory.Transcendence.Modularity
