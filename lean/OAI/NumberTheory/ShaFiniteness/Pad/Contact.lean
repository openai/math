module

public import OAI.NumberTheory.ShaFiniteness.Pad.Expansion

/-!
# Inertia contacts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real

section
variable {v w : FinEmb K p}

section
omit [NumberField K]

def sep (v w : FinEmb K p) : ℝ :=
  ⨆ x : 𝓞 K, ‖v x - w x‖

lemma sep_symm (v w : FinEmb K p) : sep v w = sep w v :=
  iSup_congr fun _ => norm_sub_rev _ _

private lemma up (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le (finEmb_norm_le_one ..) (finEmb_norm_le_one ..)

lemma sep_le (v w : FinEmb K p) : sep v w ≤ 1 :=
  ciSup_le (up v w)

lemma le_sep (v w : FinEmb K p) (x : 𝓞 K) : ‖v x - w x‖ ≤ sep v w :=
  le_ciSup (f := fun x : 𝓞 K => ‖v x - w x‖) ⟨1, by rintro _ ⟨y,rfl⟩; exact up _ _ _⟩ x

lemma contact_eq (v w : FinEmb K p) : padContact v w = -log (sep v w) :=
  rfl

lemma contact_self (v : FinEmb K p) : padContact v v = 0 := by
  simp [padContact]


lemma contact_nonneg (v w : FinEmb K p) : 0 ≤ padContact v w :=
  neg_nonneg.mpr (log_nonpos ((norm_nonneg _).trans (le_sep v w 0)) (sep_le v w))

end

private lemma outside (h : w ∉ cluster v) : ∃ x : 𝓞 K, ‖v x - w x‖ = 1 := by
  rw [mem_cluster] at h
  push Not at h
  obtain ⟨x,h⟩ := h
  exact ⟨x, (norm_sub_rev ..).trans (h.antisymm' (up ..))⟩

lemma sep_one (h : w ∉ cluster v) : sep v w = 1 := by
  obtain ⟨x,h⟩ := outside h
  exact (sep_le ..).antisymm (h ▸ le_sep v w x)

end

variable {x : ℂ}

lemma Uniform.sep (hx : Uniform K e x) (a b : Orbit K e) :
    sep (emb a) (emb b) = ‖e (rep a x) - e (rep b x)‖ := by
  apply le_antisymm
  · exact ciSup_le fun y => hx.distance_le (le_loc (y : K).property)
      (finEmb_norm_le_one (padRes K e) y) a b
  · obtain ⟨y,hy⟩ := exists_uniform K e
    exact (hy.distance_le hx.mem (hx.norm.trans_le rad_lt.le) a b).trans (le_sep (emb a) (emb b) y)

lemma sep_orbit_pos {a b : Orbit K e} (h : a ≠ b) : 0 < sep (emb a) (emb b) := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.sep, norm_pos_iff, sub_ne_zero]
  exact e.injective.ne (hx.inj.ne h)


lemma sep_pos {v w : FinEmb K p} (h : v ≠ w) : 0 < sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    rw [← emb_one] at h ⊢
    exact sep_orbit_pos (ne_of_apply_ne _ h)
  · rw [sep_one hw]; exact zero_lt_one

lemma sep_attained (v w : FinEmb K p) : ∃ x : 𝓞 K, ‖v x - w x‖ = sep v w := by
  by_cases hw : w ∈ cluster v
  · obtain ⟨e,rfl⟩ := padRes_surjective K p v
    obtain ⟨b,rfl⟩ := cluster_iff.mp hw
    obtain ⟨x,hx⟩ := exists_uniform K e
    rw [← emb_one]
    exact ⟨x, (hx.sep 1 b).symm⟩
  · rw [sep_one hw]; exact outside hw

def cost (a : Orbit K e) : ℝ := padContact (padRes K e) (emb a)


lemma Uniform.cost (hx : Uniform K e x) (a : Orbit K e) :
    cost a = -log ‖e x - e (rep a x)‖ := by
  rw [Ram.cost, ← emb_one, contact_eq, hx.sep, rep_one hx.mem]

omit [NumberField K] in
lemma cost_nonneg (a : Orbit K e) : 0 ≤ cost a := contact_nonneg _ _

omit [NumberField K] in
lemma cost_one : cost (1 : Orbit K e) = 0 := by
  rw [cost, emb_one, contact_self]

lemma Uniform.sep_pos (hx : Uniform K e x) {a : Orbit K e} (h : a ≠ 1) :
    0 < ‖e x - e (rep a x)‖ := by
  have hp := sep_orbit_pos h.symm
  rwa [hx.sep, rep_one hx.mem] at hp

lemma cost_lb {a : Orbit K e} (h : a ≠ 1) : log p.val / idx K e ≤ cost a := by
  obtain ⟨x,hx⟩ := exists_uniform K e
  rw [hx.cost, le_neg, ← neg_div, ← log_exp (-log p.val / idx K e)]
  refine log_le_log (hx.sep_pos h) ?_
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg, rep_norm a hx.mem, hx.norm, max_self]
  exact le_rfl


lemma diff_eq (K : Amb) [NumberField K] (e : Pad p) :
    localDiff K e = ∑ a : Orbit K e, cost a := by
  rw [localDiff, localDiffAt, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_of_injective _ emb_injective _ _ (fun w hw => ?_) (fun _ => rfl)).symm
  rw [contact_eq, sep_one (fun h => hw (cluster_iff.mp h)), log_one, neg_zero]

lemma diff_nonneg (K : Amb) [NumberField K] (e : Pad p) : 0 ≤ localDiff K e := by
  rw [diff_eq]
  exact Finset.sum_nonneg fun _ _ => cost_nonneg _

lemma diff_zero_of (h : ∀ a : Orbit K e, a = 1) : localDiff K e = 0 := by
  rw [diff_eq]
  exact Finset.sum_eq_zero fun a _ => by rw [h a, cost_one]

lemma diff_lb (h : ∃ a : Orbit K e, a ≠ 1) : log p.val / 2 ≤ localDiff K e := by
  classical
  have h2 : 2 ≤ idx K e := by
    rw [← card_orbit]
    obtain ⟨a,ha⟩ := h
    have : Nontrivial (Orbit K e) := ⟨a,1,ha⟩
    exact Fintype.one_lt_card
  have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
  rw [diff_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Orbit K e)), cost_one, zero_add]
  refine le_trans ?_ (Finset.sum_le_sum (fun a ha => cost_lb (Finset.ne_of_mem_erase ha)))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, card_orbit, Nat.cast_sub (by omega), Nat.cast_one, ← mul_div_assoc]

  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr idx_pos)]
  nlinarith [show (2 : ℝ) ≤ idx K e by exact_mod_cast h2]

lemma diff_zero_iff : localDiff K e = 0 ↔ ∀ g ∈ inertia e, Fixes g K := by
  constructor
  · intro h g hg
    suffices mk K (⟨g,hg⟩ : inertia e) = 1 from mk_eq_one.mp this
    by_contra ne
    have hp := log_pos (show (1 : ℝ) < p.val by exact_mod_cast p.property.one_lt)
    have := diff_lb ⟨_,ne⟩
    linarith
  · intro h
    apply diff_zero_of
    intro a
    rw [← mk_out a, mk_eq_one]
    exact h _ a.out.property

end OAI.NumberTheory.ShaFiniteness.Ram
