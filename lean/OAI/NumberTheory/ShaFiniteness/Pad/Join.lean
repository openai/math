module

public import OAI.NumberTheory.ShaFiniteness.Pad.Relative

/-!
# Local different bound for composita

Besides usual subadditivity, we use an arbitrarily-wide bound in terms of
the largest summand. Rather than introduce upper numbering, pick a
last-break automorphism; if it moves K, charge the cost inside the K-stabilizer
to cost outside it via translation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {L : Amb} [NumberField L] {e : Pad p}

open Real
open scoped Classical

lemma cost_smul (g : inertia e) (b : Orbit L e)
    (h : mk L g ≠ 1) (h' : g • b ≠ 1) (max : cost b ≤ cost (mk L g)) :
    cost b ≤ cost (g • b) := by
  rcases eq_or_ne b 1 with hb|hb
  · rw [hb, cost_one]; exact cost_nonneg _
  obtain ⟨x,hx⟩ := exists_uniform L e
  rw [hx.cost, hx.cost, neg_le_neg_iff, log_le_log_iff (hx.sep_pos h) (hx.sep_pos hb),
    rep_mk _ hx.mem] at max
  rw [hx.cost, hx.cost, neg_le_neg_iff, log_le_log_iff (hx.sep_pos h') (hx.sep_pos hb),
    rep_smul _ _ hx.mem]
  rw [← sub_add_sub_cancel (e x) (e (g.val x)) (e _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le max ?_)
  rw [← map_sub, ← map_sub g.val, (fixes_padQ_of_inertia g.property).pad_norm
    (sub_mem (loc_le hx.mem) (rep_mem b hx.mem)), map_sub]

lemma last_break (h : localDiff L e ≠ 0) :
    ∃ g ∈ inertia e, ¬ Fixes g L ∧
      ∀ (K : Amb) [NumberField K], K ≤ L → ¬ Fixes g K → localDiff L e ≤ 2 * localDiff K e := by
  obtain ⟨a,_,max⟩ := Finset.exists_max_image Finset.univ cost
    (Finset.univ_nonempty (α := Orbit L e))
  let g := a.out
  have ha : mk L g ≠ 1 := by
    rw [mk_out]
    intro hz
    rw [diff_eq] at h
    exact h (Finset.sum_eq_zero fun b hb => (cost_nonneg _).antisymm' (by
      simpa only [hz, cost_one] using max b hb))
  refine ⟨g.val,g.property,fun hf => ha (mk_eq_one.mpr hf), fun K _ hk hn => ?_⟩
  have t := stab_anti (e := e) hk
  have hne : mk K g ≠ 1 := mt mk_eq_one.mp hn
  rw [localDiff_tower t, two_mul]
  gcongr
  rw [localDiff_filter t]
  have hs {b} (hb : b ∈ fiber t 1) : restrict t (g • b) ≠ 1 := by
    rw [restrict_smul, (mem_fiber t).mp hb, smul_base]
    exact hne
  refine (Finset.sum_le_sum fun b hb => cost_smul g b ha
    (fun hz => hs hb (by rw [hz, restrict_one]))
    (by rw [mk_out]; exact max b (Finset.mem_univ _))).trans ?_
  rw [← Finset.sum_image (MulAction.injective g).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun _ hb =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs hb⟩) (fun _ _ _ => cost_nonneg _)


lemma localDiff_sup (K L : Amb) [NumberField K] [NumberField L] (e : Pad p) :
    localDiff (K ⊔ L) e ≤ localDiff K e + localDiff L e := by
  have l := stab_anti (e := e) (le_sup_left (a := K) (b := L))
  have r := stab_anti (e := e) (le_sup_right (a := K) (b := L))
  rw [localDiff_tower l, localDiff_filter r]
  gcongr 1
  rw [← Finset.add_sum_erase _ _ ((mem_fiber l).mpr (restrict_one l)), cost_one, zero_add]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩) (fun _ _ _ => cost_nonneg _)
  obtain ⟨g,rfl⟩ := mk_surjective b
  rw [restrict_mk]
  rw [Finset.mem_erase, mem_fiber, restrict_mk] at hb
  exact fun he => hb.1 (mk_eq_one.mpr (fixes_sup.mpr ⟨mk_eq_one.mp hb.2, mk_eq_one.mp he⟩))

end OAI.NumberTheory.ShaFiniteness.Ram
