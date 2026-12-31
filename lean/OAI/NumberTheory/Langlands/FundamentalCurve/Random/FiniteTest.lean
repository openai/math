module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Instrument.Good.Degree
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Order.BigOperators.Expect
import OAI.NumberTheory.Langlands.FundamentalCurve.Random.Uniform
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Finite symmetric tests
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random
open Filter Topology
open scoped RankMetric
open scoped BigOperators

variable {T : Type} [AddCommGroup T]

def batch (s : Finset T) : AddSubgroup T := AddSubgroup.closure s

theorem batch_mono : Monotone (batch (T := T)) :=
  fun _ _ h => AddSubgroup.closure_mono h

theorem mem_batch (s : Finset T) {x} (hx : x ∈ s) : x ∈ batch s :=
  AddSubgroup.subset_closure hx

theorem eventually_batch (x : T) : ∀ᶠ s in atTop, x ∈ batch s := by
  filter_upwards [eventually_ge_atTop ({x} : Finset T)] with s h
  exact mem_batch s (h (by simp))

section
variable [ht : Fact (IsAddTorsion T)]

theorem batch_finite (s : Finset T) : Finite (batch s) := by
  unfold batch
  exact AddCommGroup.finite_of_fg_isAddTorsion _
    (fun x => AddSubmonoid.isOfFinAddOrder_coe.mp (ht.out x))

scoped instance (s : Finset T) : Fintype (batch s) :=
  have := batch_finite s
  Fintype.ofFinite _

theorem batch_large [Infinite T] :
    Tendsto (fun s : Finset T => Fintype.card (batch s)) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  obtain ⟨u, e⟩ := Infinite.exists_subset_card_eq T n
  filter_upwards [eventually_ge_atTop u] with s h
  let f (x : u) : batch s := ⟨x, mem_batch s (h x.property)⟩
  simpa [e] using Fintype.card_le_of_injective f
    (fun _ _ e => Subtype.ext (congrArg (fun x : batch s => x.val) e))

end

variable {L H : Type} [CompleteLattice L]

/-- Use constraints on G only. -/
def paste (G : AddSubgroup T) (Y : G → L) : T → L :=
  open Classical in fun x => if h : x ∈ G then Y ⟨x, h⟩ else ⊤

def turn {G : AddSubgroup T} (Y : G → L) (t : G) : G → L :=
  fun x => Y (x + t)

theorem turn_paste {G : AddSubgroup T} (Y : G → L) (t : G) (x : T) :
    paste G (turn Y t) x = paste G Y (x + t) := by
  by_cases h : x ∈ G
  · rw [paste, dite_eq_left h, paste, dite_eq_left (G.add_mem h t.property)]
    rfl
  · rw [paste, dite_eq_right h, paste, dite_eq_right]
    simpa only [G.add_mem_cancel_right t.property] using h

def Instrument.quiz (I : Instrument T L H) (h : H) (G : AddSubgroup T) [Fintype G]
    (f : L → ℝ) (Y : G → L) : ℝ :=
  (𝔼 t : G, I.mass h (paste G (turn Y t))) + (𝔼 x : G, f (Y x))



theorem quiz_turn (I : Instrument T L H) (h) (G : AddSubgroup T) [Fintype G]
    (f) (Y : G → L) (t) :
    I.quiz h G f (turn Y t) = I.quiz h G f Y := by
  unfold Instrument.quiz
  congr 1
  · refine Fintype.expect_equiv (Equiv.addRight t) _ _ fun u => ?_
    have e : turn (turn Y t) u = turn Y ((Equiv.addRight t) u) :=
      funext fun _ => congrArg Y (add_assoc ..)
    rw [e]
  · exact Fintype.expect_equiv (Equiv.addRight t) _ _ fun _ => rfl

variable [Ranked L]

namespace Instrument.Good

variable {I : Instrument T L H} (good : I.Good)
include good

private theorem paste_super (G : AddSubgroup T) (h : H) :
    Supermodular (fun Y : G → L => I.mass h (paste G Y)) := by
  intro x y
  apply (good.mass_super h (paste G x) (paste G y)).trans_eq
  congr 2 <;> funext t <;> by_cases h : t ∈ G <;> simp [paste, h]

theorem quiz_super (h) (G : AddSubgroup T) [Fintype G] {f : L → ℝ}
    (sf : Supermodular f) : Supermodular (I.quiz h G f) := by
  unfold quiz
  apply Supermodular.add
  · intro x y
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun t _ => good.paste_super G h (turn x t) (turn y t)
  · intro x y
    rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun t _ => sf (x t) (y t)

theorem quiz_bound (h) (G : AddSubgroup T) [Fintype G]
    {f : L → ℝ} (sf : Supermodular f) (bf : ∃ c, ∀ x, f x ≤ c)
    {a b : L} {r : ℝ}
    (bound : ∀ x ∈ Set.Icc a b, I.mass h (paste G (fun _ => x)) + f x ≤ r)
    (Y : G → L) (hy : ∀ t, Y t ∈ Set.Icc a b) :
    I.quiz h G f Y ≤ r := by
  apply symmetric_bound (good.quiz_super h G sf) (quiz_turn I h G f) _ _ Y hy
  · obtain ⟨c, hc⟩ := bf
    refine ⟨I.mass h ⊤ + c, fun X _ => add_le_add ?_ ?_⟩
    · exact Finset.expect_le (by simp) fun t _ => good.mass_mono h le_top
    · exact Finset.expect_le (by simp) fun t _ => hc _
  · intro x hx
    change (𝔼 _ : G, I.mass h (paste G (fun _ => x))) + (𝔼 _ : G, f x) ≤ r
    rw [Fintype.expect_const, Fintype.expect_const]
    exact bound x hx

end Instrument.Good

/-- Bounded continuous supermodular bonus. -/
structure Bonus (P : L → ℝ) : Prop where
  cont : letI := Ranked.metricSpace L; Continuous P
  super : Supermodular P
  bd : ∃ c, ∀ x, P x ≤ c

namespace Bonus

theorem const (c : ℝ) : Bonus (fun _ : L => c) := by
  let := Ranked.metricSpace L
  exact ⟨continuous_const, fun _ _ => le_rfl, c, fun _ => le_rfl⟩

theorem add {P Q : L → ℝ} (p : Bonus P) (q : Bonus Q) :
    Bonus (fun x => P x + Q x) := by
  let := Ranked.metricSpace L
  obtain ⟨a, ha⟩ := p.bd
  obtain ⟨b, hb⟩ := q.bd
  exact ⟨p.cont.add q.cont, p.super.add q.super, a + b, fun x => add_le_add (ha x) (hb x)⟩

theorem weight [CutOK L] (c : ℝ) : Bonus (fun x : L => c * rk x) := by
  let := Ranked.metricSpace L
  exact ⟨continuous_const.mul continuous_rk, fun x y => by
    rw [← mul_add, ← mul_add, rk_sup_add_rk_inf],
    |c| * rk (⊤ : L), fun _ =>
    mul_le_mul (le_abs_self _) (rk_mono le_top) (rk_nonneg _) (abs_nonneg _)⟩

end Bonus

namespace Instrument.Good

variable [CutOK L] {I : Instrument T L H} (good : I.Good)
    {P : L → ℝ} (hp : Bonus P) {a b : L} {r : ℝ}
include good hp

private theorem batch_test (h : H)
    (bound : ∀ x ∈ Set.Icc a b, I.mass h (fun _ => x) + P x < r) :
    ∀ᶠ s : Finset T in atTop, ∀ x ∈ Set.Icc a b,
      I.mass h (paste (batch s) (fun _ => x)) + P x < r := by
  let := Ranked.metricSpace L
  let C (s : Finset T) (x : L) := paste (batch s) (fun _ => x)
  let f (s : Finset T) (x : L) := I.mass h (C s x) + P x
  have anti : Antitone f := by
    intro s t le x
    refine add_le_add (good.mass_mono h ?_) le_rfl
    intro u
    by_cases e : u ∈ batch s
    · simp [C, paste, e, batch_mono le e]
    · simp [C, paste, e]
  suffices ∃ s, ∀ x ∈ Set.Icc a b, f s x < r by
    obtain ⟨s, hs⟩ := this
    filter_upwards [eventually_ge_atTop s] with t le x hx
    exact (anti le x).trans_lt (hs x hx)
  apply uniform_test f anti.directed_ge
  · intro s
    refine ((good.mass_usc h).comp ?_).add hp.cont.upperSemicontinuous
    refine continuous_pi fun x => ?_
    by_cases e : x ∈ batch s <;> simp [C, paste, e] <;> fun_prop
  · intro s
    refine Supermodular.add ?_ hp.super
    exact fun x y => good.paste_super _ _ (fun _ => x) (fun _ => y)
  · obtain ⟨c, hc⟩ := hp.bd
    exact ⟨I.mass h ⊤ + c, ∅, fun x _ => add_le_add (good.mass_mono h le_top) (hc x)⟩
  · intro x hx
    have t : Tendsto (fun s => C s x) atTop (𝓝 (fun _ => x)) := by
      refine tendsto_pi_nhds.mpr fun u => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_batch u] with s hs
      simp [C, paste, hs]
    obtain ⟨s, hs⟩ := (t.eventually (good.mass_usc h _ _ (lt_sub_iff_add_lt.mpr (bound x hx)))).exists
    exact ⟨s, lt_sub_iff_add_lt.mp hs⟩

variable [Infinite T] [Fact (IsAddTorsion T)]

theorem finite_test
    (bound : ∀ x ∈ Set.Icc a b, I.degree x < ↑(r - P x)) :
    ∀ᶠ d : ℤ in atTop, ∀ᶠ s : Finset T in atTop,
      ∀ Y : batch s → L, (∀ t, Y t ∈ Set.Icc a b) →
      I.quiz (I.center d) (batch s) (fun x => P x + -(d : ℝ) * rk x) Y ≤ r := by
  let := Ranked.metricSpace L
  let Q (d : ℤ) (x : L) := P x + -(d : ℝ) * rk x
  have bq (d) : Bonus (Q d) := hp.add (.weight _)
  let f (d : ℤ) (x : L) := I.mass (I.center d) (fun _ => x) + Q d x
  have anti : Antitone f := by
    refine antitone_iff_forall_lt.mpr fun i j lt x => ?_
    have h := good.balance_anti
      (show I.wt (I.center i) < I.wt (I.center j) by simpa [good.wt_center])
      (show ∀ _ : T, x ≤ x from fun _ => le_rfl)
    simp only [balance, good.wt_center] at h
    dsimp [f, Q]
    linarith
  suffices ∃ d, ∀ x ∈ Set.Icc a b, f d x < r by
    obtain ⟨d, hd⟩ := this
    filter_upwards [eventually_ge_atTop d] with i hi
    filter_upwards [good.batch_test (bq i) (I.center i)
      (fun x hx => (anti hi x).trans_lt (hd x hx))] with s hs
    exact good.quiz_bound _ _ (bq i).super (bq i).bd (fun x hx => (hs x hx).le)
  apply uniform_test f anti.directed_ge
  · intro d
    exact ((good.mass_usc _).comp (continuous_pi fun _ => continuous_id)).add
      (bq d).cont.upperSemicontinuous
  · exact fun d => Supermodular.add
      (fun x y => good.mass_super (I.center d) (fun _ => x) (fun _ => y)) (bq d).super
  · obtain ⟨c, hc⟩ := (bq 0).bd
    exact ⟨I.mass (I.center 0) ⊤ + c, 0, fun x _ => add_le_add (good.mass_mono _ le_top) (hc x)⟩
  · intro x hx
    have := bound x hx
    rw [good.degree_val, val, iInf_lt_iff] at this
    obtain ⟨d, hd⟩ := this
    rw [EReal.coe_lt_coe_iff] at hd
    exact ⟨d, by dsimp [f, Q]; linarith⟩

end Instrument.Good

end OAI.NumberTheory.Langlands.FundamentalCurve.Random
