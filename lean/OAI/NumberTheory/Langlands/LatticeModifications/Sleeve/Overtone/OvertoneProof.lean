module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Overtone
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Chart

/-!
# The squeeze argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sleeve

set_option autoImplicit false

open PIT Supply Filter Cuisine
open scoped Topology

open Cube
open scoped Ac

namespace Overtone

private theorem nonneg {I : Type} {M : Machine I} {s : PIT.Station I} {A m x E c}
    (slot : Slot (M := M) s A m x E c) : 0 ≤ c :=
  ge_of_tendsto' slot.tends fun i =>
    mul_nonneg ((M.bench i).rank_nonneg _) ((s.s i).unit_pos _).le

private theorem abs_cost {c ε y y' A B d : ℝ} (h : 0 ≤ c) (hd : d ≤ ε/3)
    (cost : |A - B| ≤ c * d) (hy : |y' - y| ≤ ε/3) (fast : |B - c * y'| ≤ ε/3 * c) :
    |A - c * y| ≤ ε * c := by
  have g := cost.trans (mul_le_mul_of_nonneg_left hd h)
  have gy : |c * y' - c * y| ≤ c * (ε/3) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h]
    exact mul_le_mul_of_nonneg_left hy h
  calc
    |A - c * y| ≤ |A - B| + |B - c * y'| + |c * y' - c * y| :=
      (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)
    _ ≤ _ := by linarith

private theorem gap_cost {c ε A B d : ℝ} (h : 0 ≤ c) (hd : d ≤ ε/2)
    (cost : |A - B| ≤ c * d) (fast : B ≤ ε/2 * c) : A ≤ ε * c := by
  linarith [(le_abs_self _).trans cost, mul_le_mul_of_nonneg_left hd h]

private theorem cap_cost {c ε A B d δ δ' : ℝ} (h : 0 ≤ c) (hd : d ≤ ε/3)
    (cost : |A - B| ≤ c * d) (inc : δ' ≤ δ + ε/3) (fast : B ≤ c * δ' + ε/3 * c) :
    A ≤ c * δ + ε * c := by
  linarith [(le_abs_self _).trans cost, mul_le_mul_of_nonneg_left hd h,
    mul_le_mul_of_nonneg_left inc h]

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
  {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]
  {p : Plan s v Z} {J : UFrame ℕ} {κ : Type} {l : Filter κ}
  {q : κ → Plan s v Z} {wide : Qty → Prop}
  {fee : Qty → Z → ℝ} {fee' : κ → Qty → Z → ℝ}
  (o : Overtone p J l q wide fee fee')

include o

private theorem near {x} (h : wide x) (z) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k in l, fee x z - fee' k x z ≤ ε :=
  ((o.wageCont x z h).eventually
    (lt_mem_nhds (sub_lt_self (fee x z) e))).mono fun _ hk =>
      sub_le_comm.mpr (le_of_lt hk)

private theorem touch [s.U.CI] [ChartLaw] :
    ∀ᶠ k in l, (q k).side = p.side ∧
      (∀ {a x u}, p.lease a x u → (q k).lease a x u) ∧ Preview (q k) J ∧
      ∀ i, Chart p (q k) i wide fee (fee' k) := by
  filter_upwards [o.casts, o.climb] with k ⟨d, e, g, f, P⟩ h
  refine ⟨d, ?_, P, fun i => ChartLaw.chart (o.good i) (f i) e.symm
    (fun _ a => ⟨a, a⟩) (fun _ x {_ _ _ _} sw => h i x sw)⟩
  intro a x u m
  rw [g]
  exact m

variable [l.NeBot] [s.U.CI] [ChartLaw]

/-- Issue a baton *first* by sings, then tune as accurately as needed
(at the finitely many vertices of one test). -/
private theorem song {b w r} (hw : (p.side b).turn w r) :
    ∃ f, (p.side b).Offers J w r f ∧ p.Courts J b w r f := by
  obtain ⟨f, s', offers⟩ := o.sings hw
  refine ⟨f, s', ?_⟩
  intro n dim z a x u hz term0 path ε e
  have active (t) := o.wage (term0 t)
  have mono h t (edge : Edge h t) : x h ≤ x t := by
    rw [(path h t edge).1]
    exact le_add_of_nonneg_right (o.rise hw)
  let N : ℝ := Fintype.card (Vtx n)
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⊥⟩)
  have half := half_pos e
  let δ := ε/2/N
  have err : ε/2 + N * δ ≤ ε := by
    rw [mul_comm N, div_mul_cancel₀ _ hN.ne', add_halves]
  have near : ∀ᶠ k in l, ∀ t, fee (x t) z - fee' k (x t) z ≤ δ :=
    eventually_all.mpr fun t => o.near (active t) z (div_pos half hN)
  obtain ⟨k, court, diff, side, lease, -, C⟩ :=
    (offers.and (near.and o.touch)).exists
  have dim' : ((q k).side b).d < n := by rw [side]; exact dim
  refine (court dim' z a x u hz (fun t => lease (term0 t)) path _ half).mono ?_
  intro i at_i Y P op paid A m E c pack
  have hc := nonneg (pack.slot ⊥)
  rw [← side] at paid
  exact (C i).test hc pack active mono diff err (at_i paid pack)

/-- Preview squeeze: after fixing the requests (including tolerances and zone),
one approximating plan is close enough by the chart estimates. That plan
comes with a Preview, and even a Courts guarantee *for the Baton sequence
fixed in advance* in the cube case. So we get the requested estimate
eventually in the row filter, with no extra dependence (say, on slots)
introduced in that eventuality. -/
theorem play : Preview p J where
  issues := o.song
  predicts := by
    intro a x u term0 z ε e
    have he : 0 < ε/3 := by positivity
    have joy := Metric.tendsto_nhds.mp (o.joy a x u z) _ he
    have hx := o.wage term0
    obtain ⟨k, hy, hd, -, lease, P, C⟩ :=
      (joy.and ((o.near hx z he).and o.touch)).exists
    rw [Real.dist_eq] at hy
    refine (P.predicts (lease term0) z _ he).mono ?_
    intro i at_i A m E c slot
    exact abs_cost (nonneg slot) hd ((C i).spot hx slot z a u) hy.le (at_i slot)
  carrier := by
    intro a x u u' term0 term0' z cross ε e
    have he := half_pos e
    have hx := o.wage term0
    obtain ⟨k, col, hd, -, lease, P, C⟩ :=
      ((o.color cross).and ((o.near hx z he).and o.touch)).exists
    refine (P.carrier (lease term0) (lease term0') z col _ he).mono ?_
    intro i at_i A m E c slot
    exact gap_cost (nonneg slot) hd
      ((C i).defect hx slot z a u (!a) u') (at_i slot)
  capacity := by
    intro a x u u' term0 term0' z δ allow ε e
    have he : 0 < ε/3 := by positivity
    have hx := o.wage term0
    obtain ⟨k, ⟨δ', inc, allow'⟩, hd, -, lease, P, C⟩ :=
      ((o.plus allow _ he).and ((o.near hx z he).and o.touch)).exists
    refine (P.capacity (lease term0) (lease term0') z δ' allow' _ he).mono ?_
    intro i at_i A m E c slot
    exact cap_cost (nonneg slot) hd
      ((C i).union hx slot z a u (!a) u') inc (at_i slot)

end Overtone

end OAI.NumberTheory.Langlands.LatticeModifications.Sleeve
