module

public import OAI.NumberTheory.Langlands.LatticeModifications.Width.API
import OAI.NumberTheory.Langlands.LatticeModifications.Width.Seed.Quantize
import OAI.NumberTheory.Langlands.LatticeModifications.Width.Twice

/-!
# Existence of a width kit
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

open scoped BigOperators
open Real (exp)

variable {ι : Type} [Fintype ι]

private theorem peel_rare_aux (D : Seed ι) {C : ℝ} (high : 2*D.tvK ≤ C)
    {r : ℝ} (μ : D.Pad r) {V : Type} [Fintype V] [Nonempty V]
    (u : V → ι → ℝ) {s : ℝ} (hrs : r + s ≤ 1)
    (small : 𝔼 i, (C * ‖u i‖ * exp (C * ‖u i‖ - 1)) ≤ s) :
    ∃ ν : D.Pad (r+s), ∀ x, 𝔼 i, ν.g (x - u i) = μ.g x := by
  have hp := D.P_pos
  have hl : 4 * D.P * exp 1 ≤ C := by unfold Seed.tvK at high; linarith
  have hp' : D.P ≤ C := by
    linarith [le_mul_of_one_le_right hp.le (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))]
  apply Seed.peel μ u hrs
  rw [le_div_iff₀' (by norm_num : (0:ℝ)<4), Finset.mul_expect]
  apply le_trans _ small
  apply Finset.expect_le_expect
  intro i _
  rw [Real.exp_sub, ←mul_div_assoc, le_div_iff₀ (by positivity)]
  unfold bill Seed.rate
  calc
    _ = (4 * D.P * exp 1) * ‖u i‖ * exp (D.P * ‖u i‖) := by ring
    _ ≤ _ := by have := hp.trans_le hp'; gcongr

public theorem nonempty (ι : Type) [Fintype ι] : Nonempty (Width ι) := by
  classical
  obtain ⟨D⟩ := exists_seed ι
  obtain ⟨c₀,samples⟩ := D.exists_samples
  let C := max (max (max 1 c₀) (max D.M (2*D.tvK))) (D.twiceK + 5 + 2*|D.M|)
  obtain ⟨⟨⟨h1,hs⟩,⟨hm,hp⟩⟩,high⟩ :
      ((1 ≤ C ∧ c₀ ≤ C) ∧ D.M ≤ C ∧ 2*D.tvK ≤ C) ∧ D.twiceK + 5 + 2*|D.M| ≤ C := by
    simp only [←max_le_iff]
    exact le_rfl
  have hc := zero_lt_one.trans_le h1
  exact ⟨{
    C := C
    one_le := h1
    Law := D.Pad
    base := D.base
    Sample := Seed.Sample
    exists_sample := samples hs
    mono := Seed.Sample.mono
    nonneg := Seed.Sample.nonneg
    equiv := Seed.Sample.equiv
    pad := Seed.Sample.pad
    change h h' := h.change h'
    mean_le h := h.mean_le.trans (add_le_add_left hm _)
    perm := Seed.Sample.perm
    spent μ := ⟨μ.spent_nonneg, μ.le⟩
    peel_rare μ _ _ _ u _ hrs small := by
      obtain ⟨ν,eq⟩ := peel_rare_aux D hp μ u hrs small
      exact ⟨ν, fun h => h.peel u eq⟩
    translate h z _ pos := by
      obtain ⟨e,he⟩ := h.translate z pos
      refine ⟨e, he.trans ?_⟩
      gcongr
      linarith [D.tvK_pos]
    twice {r μ V W _ v w b τ g} hv hw ht htb hb hrs hg _ {n} hn sizes z hz := by
      let := hw.finite
      let := Fintype.ofFinite W
      let R : Refinement := ⟨τ,g,b,n,ht,hg,ht.trans_le htb,hn⟩
      let : NeZero n := ⟨R.hn.ne'⟩
      have small : 𝔼 i, (C * ‖R.u (ι := ι) i‖ * exp (C * ‖R.u i‖ - 1)) ≤ C*τ := by
        apply Finset.expect_le Finset.univ_nonempty
        intro i _
        have h : C * ‖R.u i‖ ≤ C*τ := mul_le_mul_of_nonneg_left (R.norm_u i) hc.le
        apply le_trans _ h
        apply mul_le_of_le_one_right (by positivity)
        rw [Real.exp_le_one_iff]
        linarith [μ.spent_nonneg]
      obtain ⟨ν,eq⟩ := peel_rare_aux D hp μ R.u hrs small
      exact Seed.twice R htb hb ν eq hv hw sizes z hz high
  }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Width
