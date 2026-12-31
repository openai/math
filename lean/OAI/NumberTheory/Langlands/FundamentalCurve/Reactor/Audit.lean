module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Desk
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


structure Audit {σ : Bool} {Y : Book} {S : Set (State Test₂)} {e : Form Test₂}
    {I : Type} (l : Filter I) {r ε : I → ℝ}
    (d : ∀ i, Desk σ Y S e (r i ^ 2) (ε i))
    (s : State Test₂) : Prop where
  market : Market σ Y
  lim : Tendsto (fun i => (d i).s) l (𝓝 s)
  high : Tendsto r l atTop
  low : Tendsto ε l (𝓝 0)

namespace Audit

variable {σ : Bool} {Y : Book} {S : Set (State Test₂)} {e : Form Test₂}
    {I : Type} {l : Filter I} {r ε : I → ℝ}
    {d : ∀ i, Desk σ Y S e (r i ^ 2) (ε i)}
    {s : State Test₂} (a : Audit l d s) {U : Test₂}

include a

lemma w (U) : Tendsto (fun i => (d i).s.w U) l (𝓝 (s.w U)) :=
  ((State.w_cont _).tendsto _).comp a.lim

lemma nick : Tendsto (fun i => r i*(d i).n) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 2 * Y.call (A σ) 0)).div_atTop a.high) ?_ ?_
  · filter_upwards [a.high.eventually (eventually_ge_atTop 0)] with i hi
    exact mul_nonneg hi (d i).trade.nick_nn
  · filter_upwards [a.high.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ hi]
    linarith [(d i).trade.nick_bound]

lemma relief (hu : U ∈ interior ST.K) :
    Tendsto (fun i => (d i).X.bill U (r i)) l (𝓝 0) := by
  have h := interior_subset hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (((a.w U).div_const 2).div_atTop a.high)
    (.of_forall fun i => ((d i).valid h).bill.nn _) ?_
  filter_upwards [a.high.eventually (eventually_gt_atTop 0)] with i hi
  rw [le_div_iff₀ hi]
  linarith [(((d i).valid h).bill.byte hi.le).trans ((d i).room h _ hi.le)]

private def error (d : ∀ i, Desk σ Y S e (r i ^ 2) (ε i)) (U : Test₂) (i : I) :=
  Y.bill U (r i) + (d i).X.bill U (r i) + 2*r i*(d i).n

private lemma cheap (hu : U ∈ interior ST.K) :
    Tendsto (error d U) l (𝓝 0) := by
  unfold error
  simpa [Function.comp_def,mul_assoc] using
    ((((a.market.vanishes U).comp a.high).add (a.relief hu)).add (a.nick.const_mul 2))

private lemma squeeze {P : Test₂} (hp : P ∈ interior ST.K) (f : I → Pay)
    (pos : ∀ i, 0 ≤ f i P)
    (up : ∀ U ∈ interior ST.K, ∀ i, 0 ≤ r i → f i U ≤ error d U i)
    (V : Test₂) :
    Tendsto (fun i => f i V) l (𝓝 0) := by
  obtain ⟨m,m0,m1⟩ := ST.cone.big hp V
  obtain ⟨n,n0,n1⟩ := ST.cone.big hp (-V)
  have l₁ := (a.cheap m1).neg
  rw [neg_zero] at l₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l₁ (a.cheap n1) ?_ ?_
  · filter_upwards [a.high.eventually (eventually_ge_atTop 0)] with i hi
    have h := up _ m1 i hi
    rw [map_sub,map_smul,smul_eq_mul] at h
    linarith [mul_nonneg m0 (pos i)]
  · filter_upwards [a.high.eventually (eventually_ge_atTop 0)] with i hi
    have h := up _ n1 i hi
    rw [map_sub,map_smul,smul_eq_mul,map_neg] at h
    linarith [mul_nonneg n0 (pos i)]

lemma rate (V) : Tendsto (fun i => (d i).τ V) l (𝓝 0) := by
  refine a.squeeze (ST.a σ) _ (fun i => (d i).trade.traceA) ?_ V
  intro U hu i hi
  have g : |r i| ≤ r i := (abs_of_nonneg hi).le
  have b : 0 ≤ Y.put U (-(r i)) := (a.market.valid U).down.nn _
  unfold error
  rw [Book.bill]
  linarith [(d i).trade.forward hu g,((d i).valid (interior_subset hu)).up.nn (r i)]

variable [l.NeBot]

lemma mean (V) : Y.mean V = 0 := by
  obtain ⟨p,hp⟩ := a.market.mean
  have t : Tendsto (fun i => (d i).τ V - p V) l (𝓝 0) := by
    refine a.squeeze (ST.b σ) (fun i => (d i).τ - p) ?_ ?_ V
    · intro i
      rw [LinearMap.sub_apply, ← hp]
      exact sub_nonneg.mpr (d i).trade.traceB
    · intro U hu i hi
      have g : |r i| ≤ r i := (abs_of_nonneg hi).le
      have b : 0 ≤ (d i).X.put U (-(r i)) :=
        ((d i).valid (interior_subset hu)).down.nn _
      rw [LinearMap.sub_apply, ← hp,error]
      nth_rw 2 [Book.bill]
      linarith [(d i).trade.backward hu g,(a.market.valid U).up.nn (r i)]
  rw [hp]
  linarith [tendsto_nhds_unique t ((a.rate V).sub_const (p V))]

lemma call (hu : U ∈ interior ST.K) (t : ℝ) :
    Tendsto (fun i => (d i).X.call U t) l (𝓝 (Y.call U t)) := by
  have small := (a.cheap hu).sub (a.rate U)
  have plus := small.const_add (Y.call U t)
  have minus := small.const_sub (Y.call U t)
  rw [sub_zero,add_zero] at plus
  simp only [sub_zero] at minus
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' minus plus ?_ ?_
  · filter_upwards [a.high.eventually (eventually_ge_atTop |t|)] with i hi
    unfold error
    linarith [(d i).trade.backward hu hi, a.mean U,
      ((d i).valid (interior_subset hu)).bill.nn (r i)]
  · filter_upwards [a.high.eventually (eventually_ge_atTop |t|)] with i hi
    unfold error
    linarith [(d i).trade.forward hu hi,(a.market.valid U).bill.nn (r i)]

lemma bill (hu : U ∈ interior ST.K) (t : ℝ) :
    Tendsto (fun i => (d i).X.bill U t) l (𝓝 (Y.bill U t)) := by
  simp_rw [Book.bill,Book.put,Desk.centered,Desk.mass,a.mean]
  exact (a.call hu t).add ((a.call hu _).sub_const _)

lemma credit (hu : U ∈ interior ST.K) :
    liquid (Y.bill U) ≤ ENNReal.ofReal (s.w U) := by
  have h0 : 0 ≤ s.w U := ge_of_tendsto (a.w U)
    (.of_forall fun i => (d i).legal.w_pos _)
  have f := (a.market.valid U).bill
  rw [f.ceiling h0]
  intro p hp
  exact le_of_tendsto_of_tendsto
    (f.tendsto (fun i => ((d i).valid (interior_subset hu)).bill) (a.bill hu) hp)
    (a.w U) (.of_forall fun i => (d i).room (interior_subset hu) _ hp)

lemma debit :
    s.w (A σ) ≤ (liquid (Y.bill (A σ))).toReal := by
  have fin := (lt_of_le_of_lt (a.credit (ST.a σ)) ENNReal.ofReal_lt_top).ne
  have g := a.low.const_add (liquid (Y.bill (A σ))).toReal
  rw [add_zero] at g
  apply le_of_tendsto_of_tendsto (a.w _) g
  refine .of_forall fun i => (d i).tail.trans (add_le_add_left ?_ _)
  have f := (a.market.valid (A σ)).bill
  refine le_trans (((d i).valid (interior_subset (ST.a σ))).bill.compare f ?_)
    (f.finite_ceiling fin (sq_nonneg _))
  intro t ht
  have h : |t| ≤ r i ^ 2 := by rw [abs_of_pos ht.1];exact ht.2
  unfold Book.bill Book.put
  rw [(d i).centered,(d i).mass,a.mean]
  exact add_le_add ((d i).trade.capped h)
    (sub_le_sub_right ((d i).trade.capped (by rwa [abs_neg])) _)

end Audit

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
