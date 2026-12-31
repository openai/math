module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Harbour
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Budget
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.SplitFuel
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.GradedHull

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


variable {I : Type} (U : UFrame I) (s : I → ℝ)
    (κ : Fin 2 → ℝ) (e : I → Form Test₂)

structure Summer (P : I → Plate) where
  val : State Test₂
  ax : ∀ i, AX (P i).c κ (e i)
  et : Tendsto (fun i => s i • e i) U.f (𝓝 val.e)
  wt {V} : V ∈ ST.K →
    Tendsto (fun i => s i * ((P i).c.w V).toReal) U.f (𝓝 (val.w V))

def Plate.graded (P : Plate) {n} (F : FlagChain P.obj n) (r : P.c.IsGrade F) :=
  Plate.of _ (P.c.grade F r)

variable {U s κ e}

private lemma converges {w : I → State Test₂}
    (h : ∀ i, Legal ST.K (w i))
    (lo : ∀ X ∈ ST.K, ∀ Y ∈ ST.K, ∃ b, ∀ᶠ i in U.f, b ≤ (w i).e X Y)
    {V} (hv : V ∈ interior ST.K)
    (up : ∃ b, ∀ᶠ i in U.f, (w i).w V ≤ b) :
    ∃ t, Tendsto w U.f (𝓝 t) := by
  obtain ⟨b,hb⟩ := up
  have ge : ∃ a, Tendsto (fun i => (w i).e) U.f (𝓝 a) := by
    apply Form.exists_limit ST.cone
    intro X hx
    obtain ⟨c,hc,y⟩ := ST.cone.big hv X
    obtain ⟨u,hu⟩ := lo X hx _ (interior_subset y)
    obtain ⟨v,v0⟩ := lo X hx X hx
    have m : ∀ᶠ i in U.f, (w i).e X X ∈ Icc v (c^2*b-2*u) := by
      filter_upwards [hb,hu,v0] with i ib iu iv
      have f := (h i).euler_w hx (interior_subset y)
      rw [add_sub_cancel, (h i).w_smul (interior_subset hv) hc] at f
      have p := (h i).d_pos ST.cone hx
      rw [State.d_eq] at p
      exact ⟨iv,by
        linarith [mul_le_mul_of_nonneg_left ib (sq_nonneg c),
          (h i).h_pos hx hx,(h i).g_pos (c • V - X)]⟩
    obtain ⟨a,_,ha⟩ := ul_bounded_limit (l := U.ultra) isCompact_Icc m
    exact ⟨a,ha⟩
  obtain ⟨a,ha⟩ := ge
  exact state_ul_limit (u := U.ultra) ST.cone (.of_forall h) ha tendsto_const_nhds hv hb

theorem summer [EnergyTheory.{0}]
    {P : I → Plate} (hs : ∀ i, 0 < s i) (ax : ∀ i, AX (P i).c κ (e i))
    (lo : Floor U s e)
    {n : I → ℕ} (F : ∀ i, FlagChain (P i).obj (n i)) (r : ∀ i, (P i).c.IsGrade (F i))
    {V} (hv : V ∈ interior ST.K)
    (fin : ∀ i, ((P i).c.grade (F i) (r i)).w V ≠ ∞)
    (up : ∃ b, ∀ᶠ i in U.f, s i * (((P i).c.grade (F i) (r i)).w V).toReal ≤ b) :
    ∃ t : Summer U s κ e (fun i => (P i).graded (F i) (r i)),
      (∀ i, (P i).c.Closed) → ∀ σ, t.val ∈ harbour σ (κ 0) := by
  have g i : (P i).c.Good (F i) :=
    EnergyTheory.good (ax i) (r i) hv
      (by rw [← Chart.grade_w (r i) (interior_subset hv)]; exact fin i)
  let w i := s i • (P i).c.state κ (e i) (F i)
  have ww {X} (hx : X ∈ ST.K) i :
      s i * (((P i).c.grade (F i) (r i)).w X).toReal = (w i).w X := by
    unfold w
    rw [State.w_scale,Chart.state_w _ _ _ _ hx,Chart.grade_w _ hx]
  simp_rw [ww (interior_subset hv)] at up
  obtain ⟨t,wt⟩ := converges (w := w) (U := U)
    (fun i => (EnergyTheory.legal (ax i) (g i)).smul (hs i).le)
    lo hv up
  have wc {X} (hx : X ∈ ST.K) := (((State.w_cont X).tendsto _).comp wt).congr
    (fun i => (ww hx i).symm)
  refine ⟨⟨t,fun i => EnergyTheory.grade (ax i) (g i),
    (State.e_cont.tendsto _).comp wt,wc⟩,?_⟩
  intro cl σ
  exact isClosed_closure.mem_of_tendsto wt
    (.of_forall fun i => harbour_mem (ax i) (cl i) (g i) (hs i) σ)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
