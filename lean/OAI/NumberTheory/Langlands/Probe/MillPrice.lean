module

import Mathlib.Topology.Algebra.MvPolynomial
public import OAI.NumberTheory.Langlands.Probe.Path
public import OAI.NumberTheory.Langlands.Probe.TowerAPI
public import OAI.NumberTheory.Langlands.ProbePeak
public import OAI.NumberTheory.Langlands.Probe.ForecastAPI
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.Comparison

/-!
# Rational probe pricing via tower estimates
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Filter Topology

namespace MeshMatch

variable {C D : TriCat.{0}} {P R : Price C} {Q S : Price D} {F : C ⥤ D}
    {δ c : ℝ} {X : C} {p : ℝ}

lemma of_low (m : MeshMatch P Q F δ) (lt : δ ≤ 1)
    (h : Q.Low p (F.obj X)) : P.Low p X := by
  rw [Price.low_iff_r]
  intro q l
  exact le_antisymm ((m.sends.r_le lt m.exact m.charge q X).trans_eq
    (Q.low_iff_r.mp h q l)) (P.r_nonneg ..)

lemma of_ge (m : MeshMatch P Q F δ) (lt : δ ≤ 1)
    (h : Q.Ge p (F.obj X)) : P.Ge p X := by
  rw [Price.ge_iff_r]
  intro q l
  exact le_antisymm ((m.sends.r_le lt m.exact m.charge q X).trans_eq
    (Q.ge_iff_r.mp h q l)) (P.r_nonneg ..)

lemma disp (m : MeshMatch P Q F (1/4)) (n : MeshMatch R S F (1/4))
    (v : Q.Disp S (1/4)) :
    P.Disp R (3/4) where
  low _ _ h := R.low_mono (n.of_low (by norm_num) (v.low (m.sends.low h))) (by linarith)
  high {p X} h := by
    refine n.of_ge (by norm_num) (p := p-1/2) ?_ (by linarith)
    intro a l
    simpa using v.high (m.sends.ge (P.high_ge h) (a := a+1/4) (by linarith))


lemma err (m : MeshMatch P Q F δ) (n : MeshMatch R S F δ) (pos : 0 < c)
    (h : Q.Error S.Z (c/2)) :
    P.Error R.Z c := by
  intro X
  rw [← m.charge,← n.charge]
  exact (h _).trans ((mul_le_mul_of_nonneg_left (m.cost X) (by positivity)).trans_eq (by ring))

lemma tendsto (m : MeshMatch P Q F (1/4))
    {α : Type*} {l : Filter α} {R : α → Price C} {S : α → Price D}
    (t : Tendsto S l (𝓝 Q)) (v : ∀ᶠ a in l, MeshMatch (R a) (S a) F (1/4)) :
    Tendsto R l (𝓝 P) := by
  refine Price.tendsto_of_error (d := 3/4) (by norm_num) ?_ ?_
  · filter_upwards [v,Price.tendsto_iff.mp t (1/4) (by norm_num)] with a n q
    exact m.disp n q.disp
  · intro e pos
    filter_upwards [v,t.eventually (Q.eventually_error (half_pos pos))] with a n q
    exact m.err n pos q

end MeshMatch

open DG

/-- Mesh projection as an exact functor. -/
abbrev foot {ι : Type} (d : ι → ℕ) (A : DGCat.{0}) [Stable A] (u : Zoom ι) :
    (cat ℚ d A).triCat ⥤ (cat ℤ d A).triCat :=
  (u.mesh d A).h


variable {ι : Type} [Fintype ι] {d : ι → ℕ}
    {A : DGCat.{0}} [Stable A] {P : Price A.triCat}
    {V : (ι → ℂ) → Price (cat ℤ d A).triCat} {r : TollRate}

/-- Agreement between the price and all mesh prices. -/
structure Surveyed (V : (ι → ℂ) → Price (cat ℤ d A).triCat)
    (z : ι → ℂ) (W : Price (cat ℚ d A).triCat) : Prop where
  charge (u : Zoom ι) (X) : (V (u.param z)).Z ((foot d A u).obj X) = W.Z X
  strict (u : Zoom ι) (e : ℝ) (le : slippage d (u.param z) < e) :
    W.Strict (V (u.param z)) (foot d A u) e

omit [Fintype ι] in
lemma foot_exact (u) : TriCat.Exact (foot d A u) :=
  (u.mesh d A).exact

variable {z : ι → ℂ} (hz : z ∈ upper)

include hz

lemma slippage_tendsto (d) :
    Tendsto (fun n => slippage d ((Zoom.factorial ι n).param z)) atTop (𝓝 0) := by
  simp only [slippage]
  simpa using tendsto_finsetSum Finset.univ (fun i _ => tendsto_const_nhds.div_atTop
    (a := (Price.brody (dim d) + d i) * drift d i) (Zoom.tendsto_factorial_im hz i))

omit hz in
private lemma compose_strict {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}
    {F : C ⥤ D} {G : D ⥤ E} {a b} (h : P.Strict Q F a) (g : Q.Strict R G b) :
    P.Strict R (F ⋙ G) (a+b) where
  high _ _ x := by rw [← sub_sub]; exact g.high (h.high x)
  low _ _ x := by rw [← add_assoc]; exact g.low (h.low x)

set_option backward.isDefEq.lazyProjDelta false in
lemma surveyed [Price.Brody] [Price.RelationAPI] [MarchAPI] (tower : TowerAPI)
    (h : Forecast d (tests ℤ d A) P V r) : ∃ W, Surveyed V z W := by
  let ε (i : ℕ) := (1/2 : ℝ) ^ i / 11
  have t : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 11
  have ex (i) : ∀ᶠ n in atTop, slippage d ((Zoom.factorial ι n).param z) < ε i / 4 :=
    (slippage_tendsto hz d).eventually (gt_mem_nhds (by positivity))
  obtain ⟨n,m,b⟩ := extraction_forall_of_frequently (fun i => (ex i).frequently)
  let p : March := ⟨n,m.monotone,m.tendsto_atTop⟩
  let v := p.zoom ι
  have l (i) := h.link (p.step _ i) hz
  let s : Steps (p.tower d A) := {
    P i := V ((v i).param z)
    complete _ := h.complete _
    charge i := (l i).charge
    ε := ε
    pos _ := by positivity
    small i := by
      have a : (1/2 : ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      unfold ε
      linarith
    step i := by unfold ε; rw [pow_succ]; ring
    strict i := (l i).strict.mono (b i).le
  }
  obtain ⟨W,q,w⟩ := tower _ (MarchAPI.milnor p d A) s
  change ∀ i, W.Strict (V ((v i).param z)) (foot d A (v i)) (ε i) at w
  refine ⟨W, ?_, ?_⟩
  · intro u X
    obtain ⟨i,hv⟩ := (p.sub u).exists
    rw [foot,← hv.res_mesh d A,Strict.comp_h,Functor.comp_obj]
    exact ((h.link hv hz).charge _).trans (q i X)
  · intro u e le
    obtain ⟨i,hv,lt⟩ := ((p.sub u).and (t.eventually (gt_mem_nhds (sub_pos.mpr le)))).exists
    rw [foot,← hv.res_mesh d A,Strict.comp_h]
    exact (compose_strict (w i) (h.link hv hz).strict).mono (le_of_lt (lt_sub_iff_add_lt.mp lt))


namespace Surveyed

variable {W : Price (cat ℚ d A).triCat} (s : Surveyed V z W)
  (h : Forecast d (tests ℤ d A) P V r)
include s

omit hz in
lemma quarter {u : Zoom ι} (l : slippage d (u.param z) < 1/4) :
    MeshMatch W (V (u.param z)) (foot d A u) (1/4) :=
  .of_sends (s.strict u _ l).sends (foot_exact u) (s.charge u)
    (by norm_num) le_rfl le_rfl

include h

lemma eval_mass (x : ι → ℚ) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass ((tests ℚ d A x).obj X) ≤ K * W.mass X := by
  obtain ⟨n,l,y,e⟩ := (((slippage_tendsto hz d).eventually
    (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))).and (Zoom.eventually_factorial_index x)).exists
  let u := Zoom.factorial ι n
  obtain ⟨K,pos,t⟩ := h.eval_mass (u.param_mem hz) y
  refine ⟨K*2,by positivity, fun X => ?_⟩
  rw [mul_assoc,← e,tests, ← u.eval_mesh]
  exact (t ((foot d A u).obj X)).trans (mul_le_mul_of_nonneg_left ((s.quarter l).cost X) pos.le)


lemma eval_low (x : ι → ℚ) {p X} (a : W.Low p X) :
    P.Low (p + left d z (real x)) ((tests ℚ d A x).obj X) := by
  rw [P.low_iff_r]
  intro q l
  obtain ⟨e,pos,b⟩ := exists_between (sub_pos.mpr l)
  obtain ⟨n,v,y,g⟩ := (((slippage_tendsto hz d).eventually
    (gt_mem_nhds pos)).and (Zoom.eventually_factorial_index x)).exists
  subst x
  let u := Zoom.factorial ι n
  have t := h.simple_low (u.param_mem hz) y ((s.strict u e v).sends.low a)
  rw [← real_cast, Zoom.param_left] at t
  rw [tests, ← u.eval_mesh]
  exact P.low_iff_r.mp t q (by unfold Zoom.index at b; unfold u; linarith)


lemma eval_ge (x : ι → ℚ) {p X} (a : W.Ge p X) :
    P.Ge (p - right d z (real x)) ((tests ℚ d A x).obj X) := by
  rw [P.ge_iff_r]
  intro q l
  obtain ⟨e,pos,b⟩ := exists_between (sub_pos.mpr l)
  obtain ⟨n,v,y,g⟩ := (((slippage_tendsto hz d).eventually
    (gt_mem_nhds pos)).and (Zoom.eventually_factorial_index x)).exists
  subst x
  let u := Zoom.factorial ι n
  have t := h.simple_ge (u.param_mem hz) y ((s.strict u e v).sends.ge a)
  rw [← real_cast, Zoom.param_right] at t
  rw [tests, ← u.eval_mesh]
  exact P.ge_iff_r.mp t q (by unfold Zoom.index at b; unfold u; linarith)


lemma complete [Price.DiagPeakAPI] (pc : P.Complete) :
    W.Complete := by
  refine Price.Peaks.probe ?_ pc (fun x => ?_)
  · obtain ⟨n,l⟩ := ((slippage_tendsto hz d).eventually
      (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))).exists
    let u := Zoom.factorial ι n
    obtain ⟨K,_,k⟩ := h.recover_mass (u.param_mem hz) 0
    have := (finite_box d 0).to_subtype
    refine Price.Peaks.finite (fun x : box d 0 => corner d (u.index x.val)) (2*K)
      (fun X e pos a => ?_)
    rw [mul_assoc]
    refine ((s.quarter l).recover X).trans (mul_le_mul_of_nonneg_left (k _ _ pos ?_) (by norm_num))
    intro y hy
    have v : P.mass ((tests ℚ d A (u.index y)).obj X) ≤ e := a ⟨y,hy⟩
    rw [tests, ← u.eval_mesh] at v
    exact v
  · obtain ⟨K,_,k⟩ := s.eval_mass hz h x
    exact ⟨⟨dim d,fun _ _ g => Thread.ge_mono _ (s.eval_ge hz h x g)
      (sub_le_sub_left (right_le d hz _) _), fun _ _ l => P.low_mono (s.eval_low hz h x l)
      (add_le_add le_rfl (left_le d hz _))⟩,K,k⟩

omit s hz
variable {W : (ι → ℂ) → Price (cat ℚ d A).triCat}
  (all : ∀ z ∈ upper, Surveyed V z (W z))
include all


lemma continuousOn : ContinuousOn W upper := by
  intro z hz
  obtain ⟨n,l⟩ := ((slippage_tendsto hz d).eventually
    (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))).exists
  let u := Zoom.factorial ι n
  refine ((all z hz).quarter l).tendsto
    (h.continuousOn.comp u.continuous_param.continuousOn (fun _ => u.param_mem) z hz) ?_
  have c : ContinuousAt (slippage d) (u.param z) := by
    unfold slippage
    exact tendsto_finsetSum _ (fun i _ => continuousAt_const.div
      (Complex.continuous_im.comp (continuous_apply i)).continuousAt (u.param_mem hz i).ne')
  have b : ContinuousAt (fun w => slippage d (u.param w)) z :=
    c.comp u.continuous_param.continuousAt
  filter_upwards [b.continuousWithinAt.eventually (gt_mem_nhds l),
    self_mem_nhdsWithin] with w t hw
  exact (all w hw).quarter t


lemma stamp (X) :
    Stamp d Rat.cast (fun x => P.Z ((tests ℚ d A x).obj X)) upper (fun z => (W z).Z X) := by
  let v := Zoom.refl ι
  obtain ⟨p,b,_,qp⟩ := h.charge ((foot d A v).obj X)
  have e (z) (hz : z ∈ upper) : (W z).Z X = p.eval (-z) := by
    rw [← (all _ hz).charge v X,Zoom.refl_param]
    exact qp z hz
  refine ⟨p,b,fun x => ?_,e⟩
  let u : Zoom ι := ⟨fun _ => 1,x,fun _ => one_pos⟩
  have ex : u.index 0 = x := by ext; simp [u,Zoom.index_apply]
  let w : ι → ℂ := -(Rat.cast ∘ x)
  obtain ⟨q,_,a,c⟩ := h.charge ((foot d A u).obj X)
  have ax := a 0
  dsimp only at ax ⊢
  have target : q.eval (-(u.param w)) = p.eval (-w) := by
    let z (t : ℝ) : ι → ℂ := fun i => w i + t * Complex.I
    have t : Tendsto z (𝓝[>] 0) (𝓝 w) := by
      simpa [z,ContinuousWithinAt] using (show Continuous z by unfold z; fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)
    refine tendsto_nhds_unique_of_eventuallyEq
      (q.continuous_eval.continuousAt.tendsto.comp (u.continuous_param.continuousAt.tendsto.comp t).neg)
      (p.continuous_eval.continuousAt.tendsto.comp t.neg) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hz : z r ∈ upper := fun _ => by simpa [z,w]
    exact (c _ (u.param_mem hz)).symm.trans (((all _ hz).charge _ _).trans (e _ hz))
  rw [show -u.param w = Int.cast ∘ (0 : ι → ℤ) by ext; simp [u,w,Zoom.param_apply],
    show -w = Rat.cast ∘ x by simp [w]] at target
  conv => lhs; rw [← ex,tests, ← u.eval_mesh]
  exact ax.trans target

end Surveyed

omit hz

variable [Price.Brody] [Price.RelationAPI] [Price.DiagPeakAPI]
  [MarchAPI] [ForecastAPI] [BoxedAPI]

theorem pricingAPI (tower : TowerAPI) : PricingAPI where
  priced {ι} _ d A _ P := by
    have h := meshForecast d P
    have t (z) : ∃ W, (z ∈ upper → Surveyed (meshPrice d P) z W) ∧ W.Complete := by
      by_cases hz : z ∈ upper
      · obtain ⟨_,s⟩ := surveyed hz tower h
        exact ⟨_,fun _ => s,s.complete hz h P.property⟩
      · have n : (fun _ : ι => Complex.I) ∈ upper (ι := _) := by intro; simp
        obtain ⟨_,s⟩ := surveyed n tower h
        exact ⟨_,fun e => (hz e).elim,s.complete n h P.property⟩
    choose W w c using t
    refine ⟨W,View.model ?_ P.property⟩
    exact {
      exact _ := eval_exact ..
      complete := c
      continuousOn := Surveyed.continuousOn h w
      charge := Surveyed.stamp h w
      eval_ge hz x := (w _ hz).eval_ge hz h x
      eval_low hz x := (w _ hz).eval_low hz h x
      eval_mass hz := (w _ hz).eval_mass hz h
    }

end OAI.NumberTheory.Langlands.Probe
