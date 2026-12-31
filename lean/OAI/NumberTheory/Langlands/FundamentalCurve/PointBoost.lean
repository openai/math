module

import Mathlib.Tactic.Linarith
import OAI.LinearAlgebra.Langlands.BinaryPolar
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Boosting separations

The purely scalar part of the test amplification lemma
(Paper 2, fc:orb:amplification). We use binary polarization in place of
general binomial tests. This file proves the point-separation part and the
inductive step for also requiring low response through a grade.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Set Topology

variable {T X : Type} [TopologicalSpace X]

/-- Product-operation data for test amplification. -/
structure Booster (resp : T → X → ℝ) where
  meet : T → T → T
  join : T → T → T
  cont (t : T) : Continuous (resp t)
  nonneg (t : T) (x : X) : 0 ≤ resp t x
  le_one (t : T) (x : X) : resp t x ≤ 1
  mul (s t : T) (x : X) : resp (meet s t) x = resp s x * resp t x
  union (s t : T) (x : X) : resp (join s t) x = resp s x + resp t x - resp s x * resp t x
  lo : ∃ t, ∀ x, resp t x = 0
  hi : ∃ t, ∀ x, resp t x = 1

/-- Tests can be made arbitrarily high on A simultaneously with property P. -/
def Boost (resp : T → X → ℝ) (A : Set X) (P : T → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t, (∀ x ∈ A, 1 - ε ≤ resp t x) ∧ P t

variable {r : T → X → ℝ} {A A' B B' : Set X} {P Q : T → Prop}

omit [TopologicalSpace X] in
theorem Boost.mono (h : Boost r A P) (h' : ∀ t, P t → Q t) : Boost r A Q := by
  intro ε he
  obtain ⟨t,hi,hp⟩ := h ε he
  exact ⟨t,hi,h' t hp⟩

namespace Booster

open LinearAlgebra.Langlands

private theorem or_mono {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1) : x+x-x*x ≤ y+y-y*y := by
  have t := mul_self_le_mul_self (sub_nonneg.mpr hy) (sub_le_sub_left h 1)
  linarith

variable (b : Booster r)
include b

theorem boost_true (A : Set X) : Boost r A (fun _ => True) := by
  intro ε he

  obtain ⟨t, ht⟩ := b.hi
  exact ⟨t, fun x _ => by rw [ht]; exact sub_le_self _ he.le, trivial⟩

/-- Combine low-response requirements at the cost of decreasing errors. -/
theorem combine {U : T → Prop} (hP : Boost r A P) (hQ : Boost r A Q)
    (h : ∀ s t, P s → Q t → U (b.meet s t)) : Boost r A U := by
  intro ε he
  obtain ⟨s,hs,hps⟩ := hP _ (half_pos he)
  obtain ⟨t,ht,hqt⟩ := hQ _ (half_pos he)
  refine ⟨_, ?_, h s t hps hqt⟩
  intro x hx
  rw [b.mul]
  have hz := mul_nonneg (sub_nonneg.mpr (b.le_one s x)) (sub_nonneg.mpr (b.le_one t x))
  linarith only [hs x hx, ht x hx, hz]

/-- Boost from a single test with low cost per success. -/
theorem polar {cost : T → ℝ → Prop}
    (nn : ∀ {t q}, cost t q → 0 ≤ q)
    (step : ∀ {t q}, cost t q → ∃ a c, cost (b.meet t t) a ∧ cost (b.join t t) c ∧ a+c ≤ q+q)
    {δ p q : ℝ} (hδ : 0 ≤ δ) (hp : p ∈ Icc (0 : ℝ) 1)
    {t₀ : T} (h₁ : ∀ x ∈ A, p ≤ r t₀ x) (h₂ : cost t₀ q)
    (h₃ : q < δ * p) :
    Boost r A (fun t => ∃ q ≤ δ, cost t q) := by
  let S (x y : ℝ) := x ∈ Icc (0 : ℝ) 1 ∧ ∃ t, (∀ z ∈ A, x ≤ r t z) ∧ cost t y

  have pol : BinaryPolar S := by
    refine ⟨fun h => h.1.1, fun h => h.1.2, ?_⟩
    rintro x y ⟨⟨h0,hx⟩,t,ht,hc⟩
    obtain ⟨a,c,ha,hc,hac⟩ := step hc
    refine ⟨a,c,⟨⟨mul_self_nonneg _, (mul_le_of_le_one_right h0 hx).trans hx⟩,
      b.meet t t, ?_,ha⟩, ⟨?_, b.join t t, ?_,hc⟩, hac⟩
    · intro z hz; rw [b.mul]; exact mul_self_le_mul_self h0 (ht z hz)
    · constructor <;> linarith only [or_mono h0 hx, or_mono hx le_rfl]
    · intro z hz; rw [b.union]; exact or_mono (ht z hz) (b.le_one t z)
  have bound : ∀ {x y}, S x y → -y ≤ 0 * x := by
    rintro x y ⟨-,t,-,h⟩
    simpa using nn h
  intro ε he
  obtain ⟨x,y,⟨hx,t,ht,hc⟩,high,low⟩ := pol.approach bound ⟨hp,t₀,h₁,h₂⟩ h₃ he
  exact ⟨t, fun z hz => high.le.trans (ht z hz), y,
    low.le.trans (mul_le_of_le_one_right hδ hx.2), hc⟩

theorem polar_cost (cost : T → ℝ)
    (nn : ∀ t, 0 ≤ cost t)
    (step : ∀ t, cost (b.meet t t) + cost (b.join t t) ≤ cost t + cost t)
    {δ p : ℝ} (hδ : 0 ≤ δ) (hp : p ∈ Icc (0 : ℝ) 1)
    (t : T) (hi : ∀ x ∈ A, p ≤ r t x) (low : cost t < δ * p) :
    Boost r A (fun u => cost u ≤ δ) := by
  refine Boost.mono (b.polar (cost := fun x y => cost x = y) ?_ ?_ hδ hp hi rfl low) ?_
  · rintro x _ rfl; exact nn x
  · rintro x _ rfl; exact ⟨_,_,rfl,rfl,step x⟩
  · rintro x ⟨_,h,rfl⟩; exact h

private def Separates (r : T → X → ℝ) (A B : Set X) : Prop :=
  ∀ δ : ℝ, 0 < δ → Boost r A (fun t => ∀ x ∈ B, r t x ≤ δ)

omit [TopologicalSpace X] b in
private theorem Separates.subset (h : Separates r A B)
    (a : A' ⊆ A) (c : B' ⊆ B) : Separates r A' B' := by
  intro δ hd ε he
  obtain ⟨t,hi,lo⟩ := h _ hd _ he
  exact ⟨t, fun x hx => hi x (a hx), fun x hx => lo x (c hx)⟩

private theorem powTest (t : T) (n : ℕ) : ∃ s, ∀ x, r s x = (r t x) ^ n := by
  induction n with
  | zero => simpa using b.hi

  | succ n ih =>
    obtain ⟨s, h⟩ := ih
    exact ⟨b.meet s t, fun x => by rw [b.mul, h, pow_succ]⟩

private theorem separates_of_gap (t : T)
    {l u : ℝ} (lp : 0 ≤ l) (mid : l < u) (u1 : u ≤ 1)
    (hi : ∀ x ∈ A, u ≤ r t x)
    (lo : ∀ x ∈ B, r t x ≤ l) :
    Separates r A B := by
  intro δ hd
  have up := lp.trans_lt mid
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd ((div_lt_one up).mpr mid)
  rw [div_pow, div_lt_iff₀ (pow_pos up n)] at hn
  obtain ⟨s,hs⟩ := b.powTest t n
  let cost := fun t q => q ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ B, r t x ≤ q
  have h₁ (x) (hx : x ∈ A) : u^n ≤ r s x := by
    rw [hs]; exact pow_le_pow_left₀ up.le (hi x hx) n
  have h₂ : cost s (l^n) := by
    refine ⟨⟨pow_nonneg lp n, pow_le_one₀ lp (mid.le.trans u1)⟩, fun x hx => ?_⟩
    rw [hs]; exact pow_le_pow_left₀ (b.nonneg ..) (lo x hx) n
  have hun : u^n ∈ Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg up.le n, pow_le_one₀ up.le u1⟩
  refine Boost.mono (b.polar (cost := cost) (fun h => h.1.1) ?_ hd.le hun h₁ h₂ hn) ?_

  · rintro v q ⟨⟨qp,q1⟩,h⟩
    refine ⟨q*q,q+q-q*q, ⟨⟨mul_self_nonneg _, (mul_le_of_le_one_right qp q1).trans q1⟩, ?_⟩,
      ⟨?_,?_⟩, by linarith⟩
    · intro x hx; rw [b.mul]; exact mul_self_le_mul_self (b.nonneg ..) (h x hx)
    · constructor <;> linarith only [or_mono qp q1, or_mono q1 le_rfl]
    · intro x hx; rw [b.union]; exact or_mono (h x hx) q1
  · rintro v ⟨q,hq,-,h⟩ x hx
    exact (h x hx).trans hq

private theorem union₀ (h : Separates r A B) (h' : Separates r A B') :
    Separates r A (B ∪ B') := by
  intro δ hd
  refine b.combine (h _ hd) (h' _ hd) ?_
  intro s t hs ht x hx
  rw [b.mul]
  rcases hx with hx | hx
  · exact (mul_le_of_le_one_right (b.nonneg s x) (b.le_one t x)).trans (hs x hx)
  · exact (mul_le_of_le_one_left (b.nonneg t x) (b.le_one s x)).trans (ht x hx)

private theorem union₁ (h : Separates r A B) (h' : Separates r A' B) :
    Separates r (A ∪ A') B := by
  intro δ hd ε he
  obtain ⟨s,hs,ls⟩ := h _ (half_pos hd) _ he
  obtain ⟨t,ht,lt⟩ := h' _ (half_pos hd) _ he
  refine ⟨b.join s t, ?_, ?_⟩
  · intro x hx
    rw [b.union]
    rcases hx with hx | hx
    · linarith only [hs x hx, mul_le_of_le_one_left (b.nonneg t x) (b.le_one s x)]
    · linarith only [ht x hx, mul_le_of_le_one_right (b.nonneg s x) (b.le_one t x)]
  · intro x hx
    rw [b.union]
    linarith only [ls x hx, lt x hx, mul_nonneg (b.nonneg s x) (b.nonneg t x)]

private theorem loc {x : X} (hb : IsCompact B)
    (h : ∀ y ∈ B, ∃ t, r t y < r t x) :
    ∃ S ∈ 𝓝 x, Separates r S B := by
  refine hb.induction_on ?_ ?_ ?_ ?_

  · refine ⟨univ, Filter.univ_mem, fun _ _ => ?_⟩
    exact (b.boost_true _).mono (by simp)
  · rintro _ _ sub ⟨S,m,g⟩
    exact ⟨S,m,g.subset subset_rfl sub⟩
  · rintro _ _ ⟨S,m,g⟩ ⟨S',m',g'⟩
    exact ⟨S ∩ S', Filter.inter_mem m m',
      b.union₀ (g.subset inter_subset_left subset_rfl) (g'.subset inter_subset_right subset_rfl)⟩
  · intro y hy
    obtain ⟨t,ht⟩ := h y hy
    obtain ⟨l,ly,lx⟩ := exists_between ht
    obtain ⟨u,lu,ux⟩ := exists_between lx
    refine ⟨{z | r t z ≤ l}, mem_nhdsWithin_of_mem_nhds ?_, {z | u ≤ r t z}, ?_, ?_⟩
    · exact (b.cont t).continuousAt.preimage_mem_nhds (ge_mem_nhds ly)
    · exact (b.cont t).continuousAt.preimage_mem_nhds (le_mem_nhds ux)
    · exact b.separates_of_gap t ((b.nonneg ..).trans ly.le) lu (ux.le.trans (b.le_one ..))
        (fun _ h => h) (fun _ h => h)

/-- Separate two compact sets almost perfectly as soon as individual pairs can be
distinguished. -/
theorem separate (ha : IsCompact A) (hb : IsCompact B)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∃ t, r t y < r t x) :
    ∀ δ : ℝ, 0 < δ → Boost r A (fun t => ∀ x ∈ B, r t x ≤ δ) := by
  change Separates r A B
  refine ha.induction_on ?_ ?_ ?_ ?_
  · intro δ hd ε _
    obtain ⟨t,ht⟩ := b.lo
    exact ⟨t, by simp, fun x _ => (ht x).le.trans hd.le⟩
  · intro _ _ sub g
    exact g.subset sub subset_rfl
  · intro _ _ g g'
    exact b.union₁ g g'
  · intro x hx
    obtain ⟨S,m,g⟩ := b.loc hb (h x hx)
    exact ⟨S,mem_nhdsWithin_of_mem_nhds m,g⟩

end Booster
end OAI.NumberTheory.Langlands.FundamentalCurve
