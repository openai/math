module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Gamma
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Comparison of principal congruence groups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open CongruenceSubgroup

variable (N : ℕ) [NeZero N] (γ : SG)

lemma sgK_mem_full :
    sgK γ ∈ (Level.full N).ka ↔ γ ∈ Gamma N := by
  simp [Level.mem_full, GL2.ext_iff]

lemma GammaQ_compat : sgQ γ ∈ GammaQ N ↔ γ ∈ Gamma N := by
  rw [mem_GammaQ, irat_sgQ, Level.ig_mem_ga, sgK_mem_full]

lemma GammaQ_eq : GammaQ N = (Gamma N).map sgQ := by
  ext x
  constructor
  · intro h
    obtain ⟨γ,rfl⟩ := GammaQ.exists_sgQ h
    exact ⟨_,(GammaQ_compat ..).mp h,rfl⟩
  · rintro ⟨γ,h,rfl⟩
    exact (GammaQ_compat ..).mpr h

lemma sgK_mem_gamma0 :
    sgK γ ∈ (Level.gamma0 N).ka ↔ γ ∈ Gamma0 N := by
  simp [Level.mem_gamma0]


lemma sgK_mem_gamma1 :
    sgK γ ∈ (Level.gamma1 N).ka ↔ γ ∈ Gamma1 N := by
  rw [Level.mem_gamma1, res_sgK, sg_c, sg_d, Gamma1_mem]
  constructor
  · rintro ⟨c,d⟩
    have e := congrArg Units.val (det_sg (ZMod N) γ)
    rw [GL2.val_det] at e
    exact ⟨by simpa [c,d] using e, d, c⟩
  · exact fun h => ⟨h.2.2,h.2.1⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
