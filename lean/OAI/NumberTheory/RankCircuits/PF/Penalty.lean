module

public import OAI.NumberTheory.RankCircuits.PF.Value

/-! Quadratic catalyst. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Filter Topology

structure Penalty (E : Type*) where
  s : Finset E
  w : E → ℝ
  pos : ∀ i, 0 < w i
  δ : ℝ
  small : 0 < δ

namespace Penalty

variable {E : Type*} (p : Penalty E)

/-- Feasible. -/
structure Ok (z : Stock E) : Prop where
  on : On p.s z
  lo : 0 ≤ z
  hi : ∀ i, z i ≤ 2*p.δ

def cost (z : Stock E) :=
  ∑ i ∈ p.s, p.w i / p.δ * (z i - p.δ)^2

def price (z : Stock E) (i : E) :=
  2 * (p.w i / p.δ) * (z i - p.δ)

variable {z x : Stock E}

lemma bound (h : p.Ok z) (i : E) : |p.price z i| ≤ 2 * p.w i := by
  have : 0 ≤ z i := h.lo i
  cash [p.small,p.pos i,h.hi i] unfold [price]

lemma mix_ok (hx : p.Ok x) (hz : p.Ok z) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    p.Ok (t • x + (1-t) • z) := by
  refine ⟨(hx.on.smul _).add (hz.on.smul _),
    add_nonneg (smul_nonneg h0 hx.lo) (smul_nonneg (by cash) hz.lo), fun i => ?_⟩
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  cash [hx.hi i,hz.hi i]


lemma convex {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x z : Stock E) :
    p.cost (t • x + (1-t) • z) ≤ t * p.cost x + (1-t) * p.cost z := by
  unfold cost
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  have h : 0 ≤ (p.w i / p.δ) * t * (1-t) * (x i - z i)^2 := by
    cash [p.pos i,p.small]
  cash only [h]

lemma expense (z : Stock E) (hx : On p.s x) {g : ℝ}
    (hg : bill (p.price z) x < g) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), p.cost (z + r • x) < p.cost z + r*g := by
  let b := bill (p.price z) x
  let c := ∑ i ∈ p.s, p.w i / p.δ * (x i)^2
  have h : Tendsto (fun r : ℝ => b + r*c) (𝓝[>] 0) (𝓝 b) := by
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (t.mul_const c).const_add b
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hg)] with r hr hr'
  refine lt_of_eq_of_lt ?_ (add_lt_add_right (mul_lt_mul_of_pos_left hr' hr) (p.cost z))
  unfold cost b c
  simp only [hx.cost, Finset.mul_sum, ← Finset.sum_add_distrib]

  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  cash only unfold [price]

structure Inside (z : Stock E) : Prop extends p.Ok z where
  interior : ∀ i ∈ p.s, 0 < z i ∧ z i < 2*p.δ

lemma feasible (hz : p.Inside z) (hx : On p.s x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), p.Ok (z + r • x) := by
  have H : ∀ᶠ r in 𝓝 (0:ℝ), ∀ i ∈ p.s, (z + r • x) i ∈ Set.Icc 0 (2*p.δ) := by
    refine (eventually_all_finset _).mpr (fun i hi => ?_)
    have t : Tendsto (fun r : ℝ => (z + r • x) i) (𝓝 0) (𝓝 (z i)) := by
      have u : Continuous (fun r : ℝ => z i + r * x i) := by fun_prop
      simpa using u.tendsto 0
    exact t.eventually (Icc_mem_nhds (hz.interior i hi).1 (hz.interior i hi).2)
  filter_upwards [H.filter_mono nhdsWithin_le_nhds] with r hr
  have hon := hz.on.add (hx.smul r)
  have hh i : (z + r • x) i ∈ Set.Icc 0 (2*p.δ) := by
    by_cases hi : i ∈ p.s
    · exact hr i hi
    rw [hon i hi]; exact ⟨le_rfl, by cash [p.small]⟩
  exact ⟨hon, fun i => (hh i).1, fun i => (hh i).2⟩


lemma reset (hz : p.Ok z) {i} (hi : i ∈ p.s) :
    let x := z + (p.δ - z i) • lot i
    p.Ok x ∧ p.cost z - p.cost x = p.w i / p.δ * (z i - p.δ)^2 := by
  classical
  intro x
  have e : x i = p.δ := by simp [x, lot_apply]
  have eq j (hj : j ≠ i) : x j = z j := by simp [x, lot_apply,hj.symm]
  have b j : 0 ≤ x j ∧ x j ≤ 2*p.δ := by
    obtain rfl|hne := eq_or_ne j i
    · constructor <;> cash [p.small]
    rw [eq j hne]
    exact ⟨hz.lo j,hz.hi j⟩
  refine ⟨⟨fun j hj => (eq j (ne_of_mem_of_not_mem hi hj).symm).trans (hz.on j hj),
    fun j => (b j).1, fun j => (b j).2⟩, ?_⟩
  unfold cost
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi (by
    intro j _ hj; rw [eq j hj,sub_self]), e]
  cash

abbrev Dom := E → Set.Icc (0:ℝ) (2*p.δ)

instance : Nonempty p.Dom := ⟨fun _ => ⟨0, le_rfl, by cash [p.small]⟩⟩

def stock (t : p.Dom) : Stock E :=
  ∑ i ∈ p.s, (t i).val • lot i


lemma offers : Offers p.stock :=
  Offers.sum (fun i _ => (Offers.const _).smul (by fun_prop))

lemma stock_ok (t : p.Dom) : p.Ok (p.stock t) := by
  classical
  have e i : p.stock t i = if i ∈ p.s then (t i).val else 0 := by
    simp [stock,lot_apply]
  refine ⟨fun i h => by simp [e,h], ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => smul_nonneg (t i).property.1 (lot_nn i))
  · intro i
    rw [e]
    split
    · exact (t i).property.2
    · cash [p.small]

lemma exists_stock (h : p.Ok z) : ∃ t, p.stock t = z :=
  ⟨fun i => ⟨z i,h.lo i,h.hi i⟩, h.on.expand.symm⟩

lemma continuous : Continuous (fun t => p.cost (p.stock t)) :=
  continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (((p.offers.cont i).sub continuous_const).pow _))

end Penalty
end OAI.NumberTheory.RankCircuits.PF
