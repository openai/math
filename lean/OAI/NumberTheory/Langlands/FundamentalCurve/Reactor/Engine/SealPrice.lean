module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Engine

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Engine

variable {I : Type} {U : UFrame I} {β cost : ℝ} {σ : Bool}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}
variable {m : Machine U β σ μ h cost} {p : ℝ}

variable (e : Engine m p) {x : ∀ i, (e.toAisle.X i).obj}

private def slack (t : ℝ) (i : I) :=
  (ledger (m.S i).X.c).bill (A σ) t + (p+t)*rk (e.T i 0)

private lemma settle {y g : I → ℝ} {d : ℝ}
    (lim : Tendsto (fun i => m.s i * y i) U.f (𝓝 d))
    (leak : Tendsto (fun i => m.s i * g i) U.f (𝓝 0))
    (price : ∀ t, p ≤ t → ∀ᶠ i in U.f, y i ≤ (p+t)*g i + e.slack t i) :
    d ≤ 0 := by
  have hv := interior_subset (ST.a σ)
  obtain ⟨C,hC⟩ := (m.light.costs hv m.pos m.rank).1
  have h : Tendsto (fun t => (p+t)*0 + ((C/2)/t + (p+t)*0)) atTop (𝓝 0) := by
    simp only [mul_zero,zero_add,add_zero]
    exact tendsto_const_nhds.div_atTop tendsto_id
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop p] with t ht
  have tp := lt_of_lt_of_le e.toAisle.pos ht
  apply le_of_tendsto_of_tendsto lim
    ((leak.const_mul _).add ((e.target_rank.const_mul _).const_add _))
  filter_upwards [price t ht,hC] with i hi ci
  have b : m.s i * (ledger (m.S i).X.c).bill (A σ) t ≤ C / 2 / t := by
    rw [le_div_iff₀ tp]
    have b := ((Ledger.valid (m.S i).X.c hv).bill.byte tp.le).trans
      (Ledger.room _ hv ((m.core i).finite _ hv) tp.le)
    linarith [mul_le_mul_of_nonneg_left b (m.pos i).le]
  unfold slack at hi
  linarith [mul_le_mul_of_nonneg_left hi (m.pos i).le]

lemma low (reg : ∀ᶠ i in U.f, (e.toAisle.X i).c.reg (x i))
    {d r}
    (td : Tendsto (fun i => m.s i * (e.toAisle.X i).c.d (A σ) (x i)) U.f (𝓝 d))
    (tr : Tendsto (fun i => m.s i * rk (x i)) U.f (𝓝 r))
    (leak : Tendsto (fun i =>
      m.s i * gap (e.core i (x i)) (e.step i (m.anchor i))) U.f (𝓝 0)) :
    d ≤ -p * r := by
  rw [neg_mul,le_neg_iff_add_nonpos_right]
  refine e.settle (y := fun i => (e.toAisle.X i).c.d (A σ) (x i) + p*rk (x i))
    ?_ leak ?_
  · exact (td.add (tr.const_mul p)).congr (fun _ => by ring)
  intro t ht
  have s : 0 ≤ p+t := by linarith [e.toAisle.pos]
  filter_upwards [reg] with i hi
  apply le_trans ((e.rail i).low ht (show p ∈ Icc (-t) p from ⟨by linarith,le_rfl⟩) hi)
  refine add_le_add (mul_le_mul_of_nonneg_left
    (Shadow.low (e.trio i) (e.target i) _) s) (add_le_add ?_ le_rfl)
  exact le_add_of_nonneg_right ((Ledger.valid _ (interior_subset (ST.a σ))).down.nn t)

lemma high (reg : ∀ᶠ i in U.f, (e.toAisle.X i).c.reg (x i))
    {d r}
    (td : Tendsto (fun i => m.s i * (e.toAisle.X i).c.d (A σ) (x i)) U.f (𝓝 d))
    (tr : Tendsto (fun i => m.s i * rk (x i)) U.f (𝓝 r))
    (leak : Tendsto (fun i =>
      m.s i * gap (e.step i (m.anchor i)) (e.core i (x i) ⊔ e.wing i ⊤)) U.f (𝓝 0)) :
    d ≤ -p * (μ.real univ - r) := by
  rw [neg_mul,le_neg_iff_add_nonpos_right]
  refine e.settle (y := fun i => (e.toAisle.X i).c.d (A σ) (x i) -
    (e.toAisle.X i).c.d (A σ) ⊤ + p*(rk (⊤ : (e.toAisle.X i).obj) - rk (x i))) ?_ leak ?_
  · have t := (td.sub (e.toAisle.total (A σ))).add ((e.toAisle.rank.sub tr).const_mul p)
    rw [sub_zero] at t
    exact t.congr fun _ => by ring
  intro t ht
  have s : 0 ≤ p+t := by linarith [e.toAisle.pos]
  filter_upwards [reg] with i hi
  apply le_trans ((e.rail i).high (e.last i) ht
    (show p ∈ Icc (-t) p from ⟨by linarith,le_rfl⟩) hi)
  refine add_le_add (mul_le_mul_of_nonneg_left
    (Shadow.high (e.trio i) (e.target i) _) s) ?_
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_left ((Ledger.valid _ (interior_subset (ST.a σ))).up.nn t))
    (mul_nonneg s (rk_nonneg _))

end Engine
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
