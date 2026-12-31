module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Grid.Taxes

/-!
# Few axes can fail a fixed budget constraint

Suppose a family B of axes fail. On the grid over a fixed finite
alphabet we test *all* their parallel slices simultaneously, and add
wires running along the grid diagonals. A diagonal has length O(m)
for m² axes; the cost to repeat the wire O(m) times cannot pay for
many failures, even allowing squared-gap tax (controlled on diagonals
and hence also parallel edges).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Grid

open Finset

variable {X K S : Type} [PseudoMetricSpace X] [Field K] [Fintype S]

@[expose] public def Pass (R : Round K) (x : Ticket X K)
    (a : S → X) (k ε : ℝ) (p : Price X K) : Prop :=
  ∃ q, Allowed R p q ∧
    bill R p q x + k * ∑ u : S×S, tax R q (a u.1) (a u.2) ≤ ε

section Bound

variable [Zero X] [MulAction ℝ X]
  [PlacementAPI]
  {R : Round K}
  {I : Type} [Fintype I] [DecidableEq I]
  {a : S → X} {k ε : ℝ}
  {p : Price (ArraySpace I X) K}
  {q : R.Place → Price (ArraySpace I X) K}

private theorem slice_lower (fr : Frame X) (x : Ticket X K)
    (hp : p.MetricLaw .trivial) (hq : Allowed R p q) {i}
    (hi : ¬ Pass R x a k ε (axis p i)) (y : ArraySpace I X) :
    ε ≤ bill R p q (x.map (slice i y)) + k * ∑ u : S×S,
      tax R q (slice i y (a u.1)) (slice i y (a u.2)) := by
  apply le_of_not_gt
  intro h
  rw [←along_slice fr hp i y] at hi
  refine hi ⟨_,fun j => (hq j).along _,?_⟩
  simpa only [bill_map,tax_slice] using h.le

private theorem counting [CurvatureAPI] [ExtensionAPI] [Nonempty S]
    (fr : Frame X) (x : Ticket X K) (hk : 0 ≤ k)
    (hp : p.MetricLaw .trivial) (hb : R.Budget p)
    (B : Finset I) (hbad : ∀ i ∈ B, ¬ Pass R x a k ε (axis p i))
    (c : ℕ) (hc : ∀ s : State I S, k * Fintype.card (S×S) *
      (dist (base a s) (tip a s) + dist (base a s) (tip a s)) ≤ c * Real.log 2) :
    B.card * ε ≤ c * rate R := by
  let t : Ticket (ArraySpace I X) K :=
    ∏ s, (∏ i ∈ B, x.map (slice i (base a s))) * line (base a s) (tip a s) ^ c
  obtain ⟨q,hq,h⟩ := hb t
  change Allowed R p q at hq
  have total : bill R p q t ≤ 0 := sub_nonpos.mpr h
  have slice := sum_le_sum (s:=univ) fun s _ => sum_le_sum fun i hi =>
    slice_lower fr x hp hq (hbad i hi) (base a s)
  have diag := sum_le_sum (s:=univ) fun s _ =>
    tax_paid hp hq _ _ (mul_nonneg hk (by positivity)) (hc s)
  simp only [t,bill_prod hp.toLaw hq,bill_mul hp.toLaw hq,bill_pow hp.toLaw hq] at total
  simp only [sum_add_distrib, ←mul_sum,sum_const,card_univ,nsmul_eq_mul] at slice diag total
  have : Nonempty X := ⟨0⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card (State I S))
  linear_combination slice + k * (grid_tax hp hq a B) + diag + total

end Bound

private abbrev Ax (m : ℕ) := Fin (m^2)

private theorem bounded [Nonempty S] (a : S → X) :
    ∃ D : ℝ, ∀ m (s : State (Ax m) S), dist (base a s) (tip a s) ≤ m * D := by
  obtain ⟨D,hD⟩ := (Set.finite_range fun u : S×S => dist (a u.1) (a u.2)).bddAbove
  have h u v : dist (a u) (a v) ≤ D := hD ⟨(u,v),rfl⟩
  have D0 := dist_nonneg.trans (h Classical.ofNonempty Classical.ofNonempty)
  refine ⟨D,fun m s => (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  rw [dist_sq]
  calc
    _ ≤ ∑ _i : Ax m, D^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg (h _ _) _
    _ = _ := by simp [Ax,mul_pow]

variable [Zero X] [MulAction ℝ X] [Nonempty S]
  [PlacementAPI] [CurvatureAPI] [ExtensionAPI]
  {P : Round K → Prop}

private theorem bound (fr : Frame X)
    (R : Round K) (hR : P R) (x : Ticket X K)
    (a : S → X) {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ m (p : Price (ArraySpace (Ax m) X) K), Successful P p →
      ∀ B : Finset (Ax m), (∀ i ∈ B, ¬ Pass R x a k ε (axis p i)) →
        B.card ≤ m * C := by
  obtain ⟨D,hD⟩ := bounded a
  obtain ⟨L,hL⟩ := exists_nat_gt (k * Fintype.card (S×S) * (D+D) / Real.log 2)
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))] at hL
  refine ⟨L * rate R / ε, fun m p hp B hB => ?_⟩
  rw [←mul_div_assoc,le_div_iff₀ hε,←mul_assoc,←Nat.cast_mul]
  refine counting fr x hk hp.metric (hp.budget R hR) B hB _ fun s => ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hD m s) (hD m s))
    (mul_nonneg hk (Nat.cast_nonneg _))).trans ?_
  rw [←mul_add,mul_left_comm _ (m:ℝ),Nat.cast_mul,mul_assoc (m:ℝ)]
  exact mul_le_mul_of_nonneg_left hL.le (Nat.cast_nonneg _)

public theorem finite_pass (fr : Frame X)
    (old : ∀ m : ℕ, ∃ p : Price (ArraySpace (Fin (m^2)) X) K, Successful P p)
    (a : S → X) {k ε : ℝ} (hk : 0 ≤ k) (hε : 0 < ε)
    {T : Type*} [Fintype T] (R : T → Round K) (hR : ∀ t, P (R t)) (x : T → Ticket X K) :
    ∃ p : Price X K, Successful P p ∧ ∀ t, Pass (R t) (x t) a k ε p := by
  classical
  choose C hC using fun t => bound fr (R t) (hR t) (x t) a hk hε
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (∑ t, C t))
  obtain ⟨hm,hlt⟩ := max_lt_iff.mp hm
  obtain ⟨p,hp⟩ := old m
  let B (t : T) : Finset (Ax m) := univ.filter fun i => ¬ Pass (R t) (x t) a k ε (axis p i)
  have h : (univ.biUnion B).card < (univ : Finset (Ax m)).card := by
    rw [←Nat.cast_lt (α:=ℝ)]
    calc
      _ ≤ (↑(∑ t, (B t).card) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ m * ∑ t, C t := by
        rw [Nat.cast_sum,mul_sum]
        exact sum_le_sum fun t _ => hC t m p hp _ (fun i hi => (mem_filter.mp hi).2)
      _ < (m : ℝ) * m := mul_lt_mul_of_pos_left hlt hm
      _ = _ := by simp [Ax,pow_two]
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨_,axis_success fr hp i,fun t => ?_⟩
  by_contra h
  exact hi (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end OAI.NumberTheory.Langlands.Tensor.Branching.Grid
