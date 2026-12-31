module

public import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
public import OAI.NumberTheory.Langlands.PNT.Operations

/-! # Positive density by a prime-weight minorant -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open Filter

open PNT Real Set

/-- A positive-mean prime sum with bounded positive part supported on the
desired set (except finitely many) forces a positive fraction of hits in
every sufficiently late window. -/
lemma hits {I : Type} {r : Rate} {S : Size I} {d C : ℝ} {w : I → ℝ}
    {Good : I → Prop}
    (h : HasPrimeLaw r S w d) (hd : 0 < d) (hC : 0 < C)
    (hminor : ∀ᶠ i in cofinite, 0 < w i → Good i ∧ w i ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∃ T : Finset I,
      c * (exp t / t) ≤ T.card ∧
      ∀ i ∈ T, S.L i ∈ Ico t (t + ε) ∧ Good i := by
  classical
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp hminor).image S.L).bddAbove
  have ht := h.total_window 0 ε (fun t => Ico t (t + ε)) fun t => by
    rw [add_zero]
    exact .Ico (by linarith)
  obtain ⟨b,bpos,hb⟩ := exists_between <|
    mul_pos (sub_pos.mpr <| exp_lt_exp.mpr hε) hd
  refine ⟨b / (2*C), by positivity, ?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds hb), eventually_gt_atTop ε,
    eventually_gt_atTop M] with t ht htε htM
  let s := Ico t (t + ε)
  change b < exp (-t) * S.total w s at ht
  rw [exp_neg, ← div_eq_inv_mul] at ht

  have hm {i} (hi : i ∈ S.window s) : S.L i ∈ s :=
    (S.mem_window bddAbove_Ico).mp hi
  have hw {i} (hi : i ∈ S.window s) : 0 < w i → Good i ∧ w i ≤ C := by
    by_contra h'
    exact (htM.trans_le (hm hi).1).not_ge (hM ⟨i, h', rfl⟩)
  let T := (S.window s).filter (fun i => 0 < w i)
  refine ⟨T, ?_, ?_⟩
  · rw [div_mul_div_comm, div_le_iff₀ (by have := hε.trans htε; positivity)]
    calc
      _ ≤ S.total w s := ((lt_div_iff₀ (exp_pos _)).mp ht).le
      _ ≤ ∑ _i ∈ T, 2*C*t := by
        rw [Size.total, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro i hi
        rw [smul_eq_mul]
        split
        · rename_i hp
          rw [mul_right_comm 2 C t]
          exact mul_le_mul (by linarith [(hm hi).2]) (hw hi hp).2 hp.le (by linarith)
        · rename_i hn
          exact mul_nonpos_of_nonneg_of_nonpos (S.L_pos _).le (not_lt.mp hn)
      _ = _ := by simp
  · intro i hi
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hi
    exact ⟨hm hs, (hw hs hp).1⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

