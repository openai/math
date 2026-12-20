module

public import OAI.NumberTheory.ShaFiniteness.ActData
public import OAI.NumberTheory.ShaFiniteness.Initial.Invite

/-!
# A spectator meeting the initial-model bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC ScaleSeq NSA Growth

private lemma dy {x : ℝˢ} (h : 1 ≤ x) : ∃ m, PowTwo m ∧ x ≤ m ∧ (m : ℝˢ) ≤ 2*x := by
  standardize with h
  exact ⟨_, (upDySpec x).2.1, (upDySpec x).2.2.1, by simpa [max_eq_right h]
    using (upDySpec x).2.2.2⟩

theorem spectator : ∃ sp : Spectator, sp.n = QN 1000000000 ∧
    (hcard sp.S : ℝˢ) ≤ Cloud 650000000 := by
  obtain ⟨m,d,h₁,h₂⟩ := dy (x := Cloud 650000001) (by trop)
  have h : (m : ℝˢ) ≤ Cloud 650000000 := by trop
  have f : Fits (HFin m) (QN 1000000000) := by
    constructor
    · trop
    rw [hcard_hFin]
    have l := show 0 ≤ hlog m ∧ hlog m ≤ hlog (Cloud 650000000) from by
      have o : (1 : ℝˢ) ≤ m := by trop
      generalize Cloud 650000000 = x at h ⊢
      standardize with o h
      exact ⟨Real.log_nonneg o, Real.log_le_log (zero_lt_one.trans_le o) h⟩
    trop
  have r : Room (HFin m) (QN 1000000000) := by
    constructor
    · rwa [hcard_hFin]
    intro k
    rw [hcard_hFin]
    have hk : Q 1000000000 ^ k ≼ₐ[Q 1000000000] 1 := by
      induction k with
      | zero => rw [pow_zero]; trop
      | succ k ih => rw [pow_succ]; trop
    exact_mod_cast show (QN 1000000000 : ℝˢ)^k ≤ m by rw [QN_cast]; trop
  have := d.hfin_ne
  exact ⟨⟨_, _, r⟩, rfl, by simpa⟩

end Assembly
end OAI.NumberTheory.ShaFiniteness
