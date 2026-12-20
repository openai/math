module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Gate
public import OAI.NumberTheory.RankCircuits.LT.Base.Reps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

def rail : Option v.reps → GL2 v.F
  | none => 1
  | some x => upper (x : v.F) * v.weft

lemma rail_mem : ∀ i, v.rail i ∈ v.ballG
  | none => v.ballG.one_mem
  | some x => v.ballG.mul_mem (upper_mem_ballG.mpr (v.reps_norm x.property)) v.weft_mem

lemma rail_cover (g : GL2 v.F) (hg : g ∈ v.ballG) :
    ∃ i, (v.rail i)⁻¹ * g ∈ v.iw := by
  obtain ⟨ha,_,hc,_⟩ := mem_ballG.mp hg
  rcases hc.lt_or_eq with hc|hc
  · exact ⟨none, by simp [rail, mem_iw, hg, hc]⟩
  obtain ⟨x,⟨hx,l⟩,_⟩ := v.reps_cover (x := g.a / g.c) (by rwa [norm_div, hc, div_one])
  refine ⟨some ⟨x,hx⟩, v.ballG.mul_mem (v.ballG.inv_mem (v.rail_mem _)) hg, ?_⟩
  have : ‖g.a - x * g.c‖ < 1 := by
    have z : g.c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ one_pos)
    rwa [div_sub' z, mul_comm g.c, norm_div, hc, div_one] at l
  rw [rail, mul_inv_rev, ← upper_neg, weft_inv]
  simpa [weft, sub_eq_add_neg]


private lemma rail_sep (i j : Option v.reps) (h : (v.rail i)⁻¹ * v.rail j ∈ v.iw) :
    i = j := by
  have l := h.2
  rcases i with _ | x
  · rcases j with _ | y
    · rfl
    · simp [rail, weft] at l
  rw [rail, mul_inv_rev, ← upper_neg, weft_inv] at l
  rcases j with _ | y
  · simp [rail, weft] at l
  · symm
    refine congrArg some (Subtype.ext (v.reps_sep y.property x.property ?_))
    simpa [rail, weft, sub_eq_add_neg, add_comm] using l

lemma terrace (good : Good K p) :
    ((v.size : ℂ) + 1) • v.eK =
      v.eI + ∑ x ∈ v.reps, point (v.place.postG (upper x * v.weft)) * v.eI := by
  have := congrArg (pushHom _ v.place.continuous_postG)
    ((avg_sub v.ballG_compact).terrace (avg_sub v.iw_compact)
     v.iw_le v.rail v.rail_mem v.rail_cover v.rail_sep)
  rw [map_smul, map_sum, Fintype.sum_option] at this
  simp only [rail, map_mul] at this
  simp only [pushHom_apply, push_point v.place.continuous_postG,
    map_one, point_one, one_mul, Fintype.card_option, Fintype.card_coe, v.card_reps good,
    Nat.cast_add, Nat.cast_one] at this
  rw [← Finset.sum_attach]
  exact this

lemma iw_cosets (good : Good K p) :
    ((v.size : ℂ) + 1) • v.eK =
      v.eI + (v.size : ℂ) • (v.eI * point (v.place.postG v.weft) * v.eI) := by
  have e := congrArg (v.eI * ·) (v.terrace good)
  rw [mul_smul_comm, eI_mul_eK, mul_add, eI_mul_self, Finset.mul_sum] at e
  rw [e, ← v.card_reps good, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
  refine congrArg _ (Finset.sum_congr rfl (fun x hx => ?_))
  rw [map_mul, point_mul, ← mul_assoc, ← mul_assoc,
      v.eI_mul_point (v.upper_mem_iw.mpr (v.reps_norm hx))]

end Spot

end OAI.NumberTheory.RankCircuits.LT
