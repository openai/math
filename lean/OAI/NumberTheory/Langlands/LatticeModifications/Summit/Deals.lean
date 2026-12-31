module

public import OAI.NumberTheory.Langlands.LatticeModifications.ParlorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Reckoning
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.ParlorEstate

/-!
# Funding budgets

For a normalized fare trace the sampler cost is
factorial of the dimension times the grade mass on the selector.
To pass to the mask budget from this sale,
rescale the weights and costs by the mask mass
(also works for a zero mask, with a dummy trace).

`DealBook` packages normalized traces and these sales,
together with their behavior under ultrafilter selection.
-/

@[expose] public section

noncomputable section

open OAI.LinearAlgebra.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology
open scoped Duo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

variable [Vent]

structure DealBook (selected : σ.O.Sale → Prop) where
  sound : σ.Sound
  avg : Mask S → σ.A.D.Trace
  average (a) : σ.A.D.Average (avg a)
  weight (a r) : σ.boothWeight a r = mass Ω a * σ.A.D.weight (avg a) r
  trades (a i) {n} : t.fan.P ≤ n →
    (σ.X i).dome.TradesFull (σ.boothHoriz i) (t.air.season n)
      (σ.crop (avg a) i) (σ.A.D.weight (avg a))
  select (U : UFrame (ℕ × Mask S)) : (∀ᶠ a in U.f, 0 < mass Ω a.2) →
    ∃ ν, selected (σ.sale ν) ∧
      Bunker.Reckoning U.f (fun a => σ.L (avg a.2)) (σ.L ν)

omit [Vent] in
lemma deals_mass_nonneg (Ω a : Mask S) : 0 ≤ mass Ω a := MeasureTheory.measureReal_nonneg

omit [Vent] in
private lemma rescale
    {J D X : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
    {P : Plaques J D} [SMul J X] {B : Sampling.Booth P X}
    {w w' : PlaqueRoot P → ℝ} {V : ℝ → Prop} {r : ℕ} {L M s : ℝ}
    (hs : 0 ≤ s) (hw : ∀ p, w' p = s * w p) (h : s * L < M)
    (hB : ∀ ε > 0, B.OpenForSale V w r (L + ε)) :
    B.OpenForSale V w' r M := by
  have hc : Continuous (fun ε => s * (L + ε)) := by fun_prop
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hε'⟩ := (pos.and
    (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds
      (show s * (L + 0) < M by simpa using h)))).exists
  change s * (L + ε) < M at hε'
  intro ξ hξ δ hδ c₀
  obtain ⟨a, b, h₁, h₂, h₃, h₄, T, hT⟩ := hB ε hε ξ hξ δ hδ c₀
  refine ⟨a, b, h₁, h₂, h₃, h₄, T, ?_⟩
  filter_upwards [hT] with j hj
  obtain ⟨Q, hQ, hL, hB⟩ := hj
  refine ⟨Q, hQ, ?_, hB⟩
  have : Q.total w' = s * Q.total w := by
    simp only [Patrol.total, hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [this, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hL hs).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hε'.le (by positivity)

namespace DealBook
variable {σ} {selected : σ.O.Sale → Prop} (b : σ.DealBook selected)

lemma paid (a) : (σ.L (b.avg a)).Paid :=
  b.sound.paid (b.average a).toBalanced

lemma dim (a i) : (σ.crop (b.avg a) i).dim = 2 * S.clock.totalDim :=
  (b.paid a).dim i |>.trans (congrArg (2 * ·) t.dim)

lemma budget_of_overhead (i G d e a q)
    (hG : G ∈ (σ.X i).farm.special.gd.positive)
    (hq : mass Ω a * Bunker.Estate.overhead (σ.L (b.avg a)) i d e G ≤ q) :
    σ.Budget i G (e - d) a q := by
  intro n hn δ hδ ζ hζ
  let := σ.A.D.action
  let := (t.air.season n).boothAction
  rw [← b.dim a i]
  apply rescale (deals_mass_nonneg Ω a) (b.weight a) _
    (b.trades a i hn _ hG (e - d) δ hδ)
  have eq : (σ.X i).dome.index (σ.crop (b.avg a) i) G (e - d) =
      ↑(σ.crop (b.avg a) i).dim.factorial *
        Bunker.Estate.overhead (σ.L (b.avg a)) i d e G := by
    erw [Dome.index, Bunker.Estate.overhead, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    refine if_congr ?_ rfl rfl
    exact (iff_of_eq (congrArg (0 < ·)
      (map_sub (((σ.L (b.avg a)).crop i).row j).eval e d))).trans sub_pos
  erw [eq, mul_comm _ (Bunker.Estate.overhead ..), ← mul_assoc]
  exact mul_lt_mul_of_pos_right (hq.trans_lt (lt_add_of_pos_right _ hζ)) (by positivity)

lemma budget_of_gross (i G Φ a q)
    (hG : G ∈ (σ.X i).farm.special.gd.positive)
    (hq : (σ.crop (b.avg a) i).gross G ≤ q) :
    σ.Budget i G Φ a (q * mass Ω a) := by
  rw [← sub_zero Φ]
  apply b.budget_of_overhead i _ 0 Φ _ _ hG
  rw [mul_comm q]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hq) (deals_mass_nonneg Ω a)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
  intro j _ _
  exact ((b.paid a).honest i).load_nonneg
    (Farm.mild_of_weak (PointedCone.mem_of_mem_algInterior hG) _)

include b in
lemma funded (i z d)
    (hG : σ.estate.H i z d ∈ (σ.X i).farm.special.gd.positive)
    (q) (hq : σ.O.gross z ≤ q) (Φ a) :
    σ.Budget i (σ.estate.H i z d) Φ a (q * mass Ω a) := by
  apply b.budget_of_gross _ _ _ _ _ hG
  apply le_trans _ hq
  have h := b.sound.policy.gross_H (b.paid a) i z d
  exact (h.symm.trans ((b.sound.gross (b.average a) z).trans
    (b.sound.gross b.sound.average z).symm)).le

end DealBook
end OAI.NumberTheory.Langlands.LatticeModifications.Summit

/-! ## Deals -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open AG Wall Worth Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Mask S} (σ : Summit t Ω)

variable {σ}

lemma Sound.exists_deal_width (h : σ.Sound) : ∃ x, σ.estate.wide x := by
  have hk : 1 < t.rent.k * (2 / t.rent.k) := by
    rw [mul_div_cancel₀ _ h.valid.rent.rate.ne']
    norm_num
  refine ⟨ClockData.PeakWidth.mk (t.rent.v + t.rent.v) 1
    (2 / t.rent.k) (2 / t.rent.k), ?_⟩
  exact PeakRent.Wide.mk one_pos hk hk (by simpa using h.valid.rent.band)

variable [Vent] {selected : σ.O.Sale → Prop} (b : σ.DealBook selected)
include b

set_option backward.isDefEq.respectTransparency.types false in
private lemma heat {x y f g} {m : ℝ} (hy : σ.O.weak y g) (hm : 1 ≤ m)
    (hx : σ.O.weak (m • y - x) (m • g - f)) (ε : ℝ) (hε : 0 < ε) :
    ∃ i G d e, σ.WeakGrade i G ∧ σ.Rep i d f ∧ σ.Rep i e g ∧
      (∀ᶠ x' in 𝓝 x, σ.Covers i G x' d m) ∧
      (∀ᶠ y' in 𝓝 y, σ.Covers i G y' e 1) ∧
      ∀ a, σ.Budget i G (σ.one i) a ((σ.O.gross y + ε) * mass Ω a) := by
  obtain ⟨w, hw⟩ := b.sound.exists_deal_width
  have hp := b.sound.paid b.sound.average.toBalanced
  obtain ⟨i, d, e, z, h, hP, hd, he, hx, hy, hgross⟩ :=
    b.sound.policy.paired_surplus hp hw hy (one_pos.trans_le hm) hx hε
  refine ⟨i, _, d, e, PointedCone.mem_of_mem_algInterior hP, hd, he,
    σ.estate.eventually_surplus hx, σ.estate.eventually_surplus ?_,
    b.funded _ _ _ hP _ hgross _⟩
  rwa [one_smul]

set_option backward.isDefEq.respectTransparency.types false in
theorem DealBook.deals : σ.Deals selected where
  heat := heat b
  ceiling {y} hy ε hε := by
    have := b.sound.policy.neBot
    let j := b.sound.policy.neBot.nonempty_of_mem (univ_mem : Set.univ ∈ σ.F.bunker.skyfilter)
    obtain ⟨i, _⟩ := j
    have h : σ.O.weak y 0 := σ.estate.weak_hor ((b.sound.height i).weak hy)
    obtain ⟨k, G, d, e, hG, _, he, _, hy', hB⟩ :=
      heat b (x := 0) (f := 0) h le_rfl (by simpa) ε hε
    have he0 : e = 0 := b.sound.policy.fee_injective k (he.trans (map_zero _).symm)
    subst e
    exact ⟨k, G, hG, hy', hB⟩
  detector {f} hf := by
    obtain ⟨w, hw⟩ := b.sound.exists_deal_width
    have := b.sound.policy.neBot
    obtain ⟨i, hf, _, hp⟩ := ((b.sound.policy.eventually_has hf).and
      (b.sound.policy.eventually_access hw)).exists
    refine ⟨i, σ.F.bunker.rep i f, hf, ?_⟩
    intro X
    obtain ⟨G, hG, h⟩ := σ.estate.big_grade hp (σ.F.bunker.rep i f) X
    refine ⟨G, PointedCone.mem_of_mem_algInterior hG, ?_, fun a =>
      ⟨_, b.budget_of_gross _ _ _ _ _ hG le_rfl⟩⟩
    intro x hx
    unfold Covers
    rw [one_smul]
    exact h x hx
  dribble U hU := by
    obtain ⟨ν, hν, hR⟩ := b.select U hU
    refine ⟨_, hν, ?_⟩
    intro x f g p hl
    change σ.estate.leak (σ.L ν) x f g p at hl
    obtain ⟨i, d, e, G, k, hd, he, heff, hk, hk', hG, hx, hp⟩ := hl
    let L := σ.F.bunker.depth i
    have hL : 0 < L := b.sound.policy.positive i
    refine ⟨i, G, d, e, L * k, PointedCone.mem_of_mem_algInterior hG,
      mul_pos hL hk, hd, he, heff, ?_, σ.estate.eventually_surplus (by rwa [one_smul]), ?_⟩
    · rw [show σ.one i = L⁻¹ • VDivR.scalar _ from rfl, smul_smul, mul_comm L k,
        mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
      exact hk'
    · filter_upwards [((hR.excess i d e G).const_mul (L * k)).eventually
        (gt_mem_nhds hp), hU] with a ha ha'
      apply b.budget_of_overhead _ _ _ _ _ _ hG
      rw [le_div_iff₀ (mul_pos hL hk), mul_assoc, mul_comm p,
        mul_comm _ (L * k)]
      exact mul_le_mul_of_nonneg_left (le_of_lt ha) ha'.le

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
