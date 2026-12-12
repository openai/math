module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.EDomAW
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GSplit

/-! # Away levels
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.DLvl


variable {q : Nat.Primes} {d : ℕ}
open Filter Topology

abbrev awayK (m : DLvl q d) : Subgroup (GLAd.Away {q}) :=
  (K m).subgroupOf _

lemma awayK_co (m : DLvl q d) : m.awayK.IsCO :=
  ⟨(R.closed_away _ _).isClosedEmbedding_subtypeVal.isCompact_preimage (K_co _).isCompact,
    (K_co _).isOpen.preimage continuous_subtype_val⟩

lemma awayK_anti : Antitone (awayK (q := q) (d := d)) :=
  fun _ _ h _ hk => K_anti h hk

variable (q d) in
lemma awayK_basis : (𝓝 (1 : GLAd.Away {q})).HasBasis
    (fun _ => True) (fun m : DLvl q d => ↑m.awayK) := by
  rw [show 𝓝 (1 : GLAd.Away {q}) = comap Subtype.val (𝓝 1) from nhds_subtype_eq_comap]
  refine (K_basis.comap _).to_hasBasis (fun m _ => ?_) (fun n _ => ⟨n,trivial,le_rfl⟩)
  obtain ⟨n,h,hn⟩ := Lvl.exists_ge_safe q m
  refine ⟨hn.dlvl d,trivial,fun g hg => K_anti h ((mem_K ..).mpr (fun r => ?_))⟩
  by_cases hq : r = q
  · subst r; rw [(R.mem_away ..).mp g.2 q (by simp)]
    exact (GLq.Kp _ _).one_mem
  · simpa [hn.depth_setDepth,hq] using
      (mem_K (hn.setDepth d) g.1).mp hg r

end OAI.NumberTheory.Transcendence.Modularity.LLC.DLvl
