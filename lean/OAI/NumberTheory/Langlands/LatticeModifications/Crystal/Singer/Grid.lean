module

import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Ladder
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Cells.Good
import Mathlib.Algebra.Field.GeomSum

/-! Product grids of geometric ladders. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open scoped Classical Topology
open Filter

namespace Ladder
variable {d : ℕ} (l : Ladder d)

private def cost {S : Type} [Fintype S] (a : S → ℕ) := ∏ k, l.fee (a k)

private theorem cost_eq {S : Type} [Fintype S] (a : S → ℕ) :
    l.cost a = levy d l.K ^ Fintype.card S * (l.r ^ d) ^ ∑ k, a k := by
  simp [cost, fee, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private def grid (n : ℕ) (S : Type) [Fintype S] : Cells S (S → Fin (n+2)) where
  box a :=
    { lo := fun k ↦ l.low (a k)
      hi := fun k ↦ l.high (a k)
      across := {k | a k ≠ 0} }
  w a := l.cost fun k ↦ (a k).val
  valid a := ⟨fun k ↦ l.low_nonneg _, fun k _ ↦ l.low_le_high _⟩
  last := ⟨fun _ ↦ Fin.last _, funext fun _ ↦ low_last _⟩
  across a k h := by
    have hk : a k ≠ 0 := (Finset.mem_filter.mp h).2
    obtain ⟨i, hi⟩ : ∃ i : Fin (n+1), a k = i.succ := ⟨_, ((a k).succ_pred hk).symm⟩
    refine ⟨Function.update a k i.castSucc, ?_, ?_⟩
    · rw [cost_eq, cost_eq]
      apply mul_lt_mul_of_pos_left _ (pow_pos l.base _)
      apply pow_lt_pow_right₀ l.rd
      refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ _, by simp [hi]⟩
      intro j _
      by_cases hj : j = k
      · simp [hj, hi]
      · simp [hj]
    · funext j
      by_cases hj : j = k <;> simp [Box.call, hj, hi, high_succ]

variable {S : Type} [Fintype S] {n : ℕ}

private theorem mass (a : S → Fin (n+2)) :
    (l.grid n S).mass d a = ∏ k, l.μ (a k) := by
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hlo := gammaPitch_atGap d (l.low_nonneg (a k))
  have hhi := gammaPitch_atGap d ((l.low_nonneg _).trans (l.low_le_high (a k)))
  simp only [Box.share, grid, Finset.mem_filter, Finset.mem_univ, true_and, hlo, hhi, μ]
  split <;> simp_all

private theorem affordable (i : Fin (n+1)) (hi : Fintype.card S * i.val ≤ n)
    (a : S → Fin (n+2))
    (hw : (l.grid n S).w a ≤ (l.grid n S).w (fun _ ↦ i.castSucc)) :
    (∀ k, 0 < (l.grid n S).s a k) ∧
      (l.grid n S).w a = weight d ((l.grid n S).s a) := by
  change l.cost _ ≤ l.cost _ at hw
  rw [cost_eq, cost_eq, mul_le_mul_iff_right₀ (pow_pos l.base _),
    pow_le_pow_iff_right₀ l.rd] at hw
  simp only [Fin.val_castSucc, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hw
  have hs (k) : (l.grid n S).s a k = l.notch (a k) := by
    have hk := Finset.single_le_sum (f := fun j ↦ (a j).val)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    exact ite_eq_left (hk.trans (hw.trans hi))
  refine ⟨fun k ↦ by rw [hs]; exact l.notch_pos _, ?_⟩
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hs, ← fee_eq]

private theorem good {k : ℕ} (hk : Fintype.card S = k) {η : ℝ}
    (i : Fin (n+1)) (hi : k * i.val ≤ n)
    (he : 1 ≤ Real.exp (-l.notch i) ^ k + η * levy d l.K ^ k)
    (hb : levy d l.K ≤ 1)
    (hm : (gamma d l.K + l.r ^ d) ^ k ≤ 1 + η * levy d l.K ^ k) :
    (l.grid n S).Good d η (levy d l.K ^ k) (l.fee (n+1) ^ k) := by
  subst k
  constructor
  · simp_rw [mass]
    rw [← Fintype.prod_sum (fun _ ↦ l.μ)]
    simp [l.total]
  · intro a
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ l.base.le)
      fun k _ ↦ by simpa [fee] using l.fee_mono.monotone (Nat.zero_le (a k).val)
  · intro a
    rw [← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (l.fee_pos _).le)
      fun k _ ↦ l.fee_mono.monotone (Nat.le_of_lt_succ (a k).isLt)
  · apply le_trans _ hm
    simp_rw [mass]
    simp only [grid, cost, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun _ i ↦ l.fee i.val * l.μ i), Finset.prod_const, Finset.card_univ]
    exact pow_le_pow_left₀
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (l.fee_pos _).le (l.μ_nonneg j)) (l.mean_bound hb) _
  · intro y Y hp hy
    refine le_trans ?_ (hp.paid hy ?_ _ (l.affordable i hi))
    · simp [decay, Cells.s, grid]
      linarith
    · exact fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (l.fee_pos _).le

private theorem choose (hd : 0 < d) (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ l : Ladder d, levy d l.K ≤ 1 ∧
      (gamma d l.K + l.r ^ d) ^ k ≤ 1 + η * levy d l.K ^ k := by
  let m g := ∑ i ∈ Finset.range k, (gamma d g + 1)^i
  have hm : Tendsto m atTop (𝓝 (∑ i ∈ Finset.range k, ((0:ℝ)+1)^i)) :=
    tendsto_finsetSum _ fun i _ ↦ ((tendsto_gamma d).add_const 1).pow i
  have h : Tendsto (fun g ↦ ((gamma d g + 1)^k - 1) * g ^ (d * k))
      atTop (𝓝 0) := by
    convert hm.mul (tendsto_gamma_mul_pow d (d*k)) using 2
    · rw [← mul_assoc, ← geom_sum_mul]
      simp [m]
    · simp
  have hfac : 0 < (d.factorial : ℝ) := by positivity
  obtain ⟨g, hg, hb, hg'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_pow_atTop hd.ne').eventually (eventually_ge_atTop (d.factorial:ℝ))).and
      (h.eventually (gt_mem_nhds (mul_pos he (pow_pos hfac k)))))).exists
  have hlt : (gamma d g + (1:ℝ)^d)^k < 1 + η * levy d g ^ k := by
    rw [one_pow, ← sub_lt_iff_lt_add', levy, div_pow, ← pow_mul, ← mul_div_assoc,
      lt_div_iff₀ (pow_pos hg _)]
    exact hg'
  have hr : Tendsto (fun r ↦ (gamma d g + r ^ d)^k) (𝓝[>] (1:ℝ))
      (𝓝 ((gamma d g + (1:ℝ)^d)^k)) :=
    (((tendsto_id.mono_left nhdsWithin_le_nhds).pow d).const_add _).pow k
  have ev : ∀ᶠ r in 𝓝[>] (1:ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr', hr''⟩ := (ev.and (hr.eventually (gt_mem_nhds hlt))).exists
  exact ⟨⟨g, r, hg, hr', hd⟩, (div_le_one (pow_pos hg _)).mpr hb, hr''.le⟩

end Ladder

public theorem Cells.exists_good {d} (hd : 0 < d) (k : ℕ) {η : ℝ} (he : 0 < η) :
    ∃ m ∈ Set.Ioc (0:ℝ) 1, ∃ M : ℝ, ∀ (S : Type) [Fintype S], Fintype.card S = k →
    ∃ (α : Type) (_ : Fintype α) (c : Cells S α), c.Good d η m M := by
  obtain ⟨l, hb, hm⟩ := Ladder.choose hd k he
  have hn : Tendsto l.notch atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt l.hr)
  have he' := ((hn.neg.rexp.pow k).add_const (η * levy d l.K ^ k))
  rw [neg_zero, Real.exp_zero, one_pow] at he'
  obtain ⟨i, hi⟩ := (he'.eventually (lt_mem_nhds
    (lt_add_of_pos_right _ (mul_pos he (pow_pos l.base k))))).exists
  let n := max i (k*i)
  refine ⟨_, ⟨pow_pos l.base k, pow_le_one₀ l.base.le hb⟩, l.fee (n+1) ^ k, ?_⟩
  intro S _ hk
  exact ⟨_, _, l.grid n S, l.good hk
    ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩ (le_max_right _ _) hi.le hb hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
