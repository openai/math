module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Machine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Spill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Summer
import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.TrancheGrade

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}


structure Aisle (m : Machine U β σ μ h cost) (p : ℝ) where
  pos : 0 < p
  F : ∀ i, FlagChain (m.S i).X.obj (m.S i).n
  reg : ∀ i, (m.S i).X.c.IsGrade (F i)
  beyond : ∀ i t, p ≤ t →
    (ledger ((m.S i).X.c.grade (F i) (reg i))).bill (A σ) t ≤
      (ledger (m.S i).X.c).bill (A σ) t

def drip (m : Machine U β σ μ h cost) (C : ℝ) :=
  ∀ t : ℝ, 0 < t → ∀ᶠ i in U.f, m.s i * spill (m.S i).X.c (A σ) t ≤ C/t^2

lemma Machine.drips (m : Machine U β σ μ h cost) : ∃ C, drip m C :=
  (m.light.costs (interior_subset (ST.a σ)) m.pos m.rank).2

namespace Aisle

variable {m : Machine U β σ μ h cost} {p : ℝ} (a : Aisle m p)

abbrev X (i : I) := (m.S i).X.graded (a.F i) (a.reg i)

private lemma control (i : I) :
    (a.X i).c.w (A σ) ≠ ∞ ∧
    spill (a.X i).c (A σ) p ≤ spill (m.S i).X.c (A σ) p ∧
    ((a.X i).c.w (A σ)).toReal ≤ ((m.S i).X.c.w (A σ)).toReal +
      4*p^2*rk (⊤ : (m.S i).X.obj) := by
  have hm := interior_subset (ST.a σ)
  have h := spill_le hm ((m.core i).finite _ hm) a.pos.le (a.beyond i)
  rwa [TrancheGrade.rk_grade] at h

lemma finite (i) : (a.X i).c.w (A σ) ≠ ∞ := (a.control i).1

lemma bound :
    ∃ C, ∀ᶠ i in U.f, m.s i * ((a.X i).c.w (A σ)).toReal ≤ C := by
  obtain ⟨b,hb⟩ := (m.light.costs (interior_subset (ST.a σ)) m.pos m.rank).1
  refine ⟨b+4*p^2*(μ.real univ + 1),?_⟩
  filter_upwards [hb,m.rank.eventually (gt_mem_nhds (lt_add_one _))] with i hi h
  linarith [mul_le_mul_of_nonneg_left (a.control i).2.2 (m.pos i).le,
    mul_le_mul_of_nonneg_left h.le (show 0 ≤ 4*p^2 by positivity)]

lemma rank :
    Tendsto (fun i => m.s i * rk (⊤ : (a.X i).obj)) U.f (𝓝 (μ.real univ)) :=
  m.rank.congr (fun i => congrArg (m.s i * ·) (TrancheGrade.rk_grade (a.F i)).symm)

lemma total V :
    Tendsto (fun i => m.s i * (a.X i).c.d V ⊤) U.f (𝓝 0) :=
  (m.total V).congr (fun i => congrArg (m.s i * ·) (TrancheGrade.total (a.reg i) V).symm)

lemma season [EnergyTheory.{0}] :
    ∃ t : Summer U m.s m.κ m.e a.X, t.val ∈ harbour σ β := by
  obtain ⟨t,ht⟩ := summer (P := fun i => (m.S i).X) m.pos m.core m.floor
    a.F a.reg (ST.a σ) a.finite a.bound
  exact ⟨t,by simpa only [m.coeff] using ht m.closed σ⟩

lemma leak {C} (hc : drip m C) :
    ∀ᶠ i in U.f, m.s i * spill (a.X i).c (A σ) p ≤ C/p^2 := by
  filter_upwards [hc p a.pos] with i hi
  exact (mul_le_mul_of_nonneg_left (a.control i).2.1 (m.pos i).le).trans hi

end Aisle

structure Snapshot {m : Machine U β σ μ h cost} {p : ℝ} (a : Aisle m p) where
  Y : Plate
  rank : rk (⊤ : Y.obj) = μ.real univ
  total (V) : Y.c.d V ⊤ = 0
  lim {V} : V ∈ ST.K → ∀ t, Tendsto
    (fun i => m.s i * (ledger (a.X i).c).call V t) U.f
    (𝓝 ((ledger Y.c).call V t))
  trade : ∃ τ n, Trade σ p (ledger Y.c) (incomeBook μ h) τ n

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
