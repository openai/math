module

public import OAI.NumberTheory.Langlands.Probe.Dyadic.Mesh
public import OAI.NumberTheory.Langlands.Probe.MillPrice
import OAI.NumberTheory.Langlands.Probe.MeshPlans
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Regular
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Dyadic probe price criterion

The continuous prices, with charge given by Euler evaluation
and the stated phase bounds on lines, are uniquely determined
(assuming the mass boundedness and completeness given in MS).
Proof: the criterion implies matching with all meshes.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.Dyadic

open Filter Topology _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type}

def emb (x : 𝔻) : ℂ := x.val
def loc (x : ι → 𝔻) : ι → ℝ := real ((inc ι).level x)

lemma emb_level (x : ι → 𝔻) : emb ∘ x = Rat.cast ∘ (inc ι).level x := by
  funext i; simp only [Function.comp_apply,emb,inc_apply]

variable [Fintype ι] {d : ι → ℕ}

lemma stamp_grid {f g} (h : Stamp d emb f upper g) (n) :
    Stamp d Int.cast (f ∘ (grid ι n).level) upper (g ∘ (zoom ι n).symm.param) := by
  refine h.change (Relabel.refl d)
    (fun x i => (zoom ι n).step i * x i + (zoom ι n).origin i)
    (fun i => ⟨_,_,fun _ => rfl⟩) (fun x => ?_) (fun z => ?_) (fun _ => Zoom.param_mem _)
  · rw [emb_level, grid_level]
    funext i
    simp [Zoom.index_apply]
  · funext i
    simp [Zoom.symm_param_apply,add_comm, sub_eq_add_neg]

omit [Fintype ι] in
private lemma stamp_ext {G : Type} {e : G → ℂ} {f f' g}
    (h : Stamp d e f upper g) (k : Stamp d e f' upper g) (x) : f x = f' x := by
  obtain ⟨p,_,u,v⟩ := h
  obtain ⟨q,_,w,t⟩ := k
  rw [u,w]
  apply congrArg
  refine MvPolynomial.funext_set (fun _ => Set.range (fun r : ℝ => r - Complex.I)) (fun _ =>
    Set.infinite_range_of_injective (fun _ _ h => by simpa using h)) (fun z hz => ?_)
  have h : -z ∈ upper := by
    intro i
    obtain ⟨_,e⟩ := hz i trivial
    rw [Pi.neg_apply,← e]
    simp
  simpa using (v _ h).symm.trans (t _ h)

lemma of_grid_stamp {f g} (h : ∀ n,
    Stamp d Int.cast (f ∘ (grid ι n).level) upper (g ∘ (zoom ι n).symm.param)) :
    Stamp d emb f upper g := by
  obtain ⟨p,b,_,w⟩ := h 0
  have c (z) (hz : z ∈ upper) : g z = p.eval (-z) := by
    have e := w _ ((zoom ι 0).param_mem hz)
    rw [Function.comp_apply,Zoom.symm_param,zoom_zero,Zoom.refl_param] at e
    exact e
  let f' x := p.eval (emb ∘ x)
  have a : Stamp d emb f' upper g := ⟨p,b,fun _ => rfl,c⟩
  refine ⟨p,b,fun x => ?_,c⟩
  obtain ⟨n,y,rfl⟩ := (grid_cofinal x).exists
  exact stamp_ext (h n) (stamp_grid a n) y

lemma right_zoom (n z x) :
    right d ((zoom ι n).param z) (realInt x) = right d z (loc ((grid ι n).level x)) := by
  rw [← real_cast,Zoom.param_right,loc,grid_level]; rfl
lemma left_zoom (n z x) :
    left d ((zoom ι n).param z) (realInt x) = left d z (loc ((grid ι n).level x)) := by
  rw [← real_cast,Zoom.param_left,loc,grid_level]; rfl

variable {C A : DGCat.{0}} [Stable C] [Stable A]

abbrev line (F : Strict C (cat 𝔻 d A)) (x) :=
  F.h ⋙ tests 𝔻 d A x

abbrev focus (F : Strict C (cat 𝔻 d A)) (n) := (mesh d n A).comp F

/-- Criteria singling out the probe prices uniquely.
Off-domain values are irrelevant; we take them also complete. -/
structure Preview (F : Strict C (cat 𝔻 d A)) (P : Price A.triCat)
    (V : (ι → ℂ) → Price C.triCat) : Prop where
  complete (z) : (V z).Complete
  continuousOn : ContinuousOn V upper
  charge (X) : Stamp d emb (fun x => P.Z ((line F x).obj X)) upper (fun z => (V z).Z X)
  ge {z p X} (hz : z ∈ upper) (x) : (V z).Ge p X →
    P.Ge (p - right d z (loc x)) ((line F x).obj X)
  low {z p X} (hz : z ∈ upper) (x) : (V z).Low p X →
    P.Low (p + left d z (loc x)) ((line F x).obj X)
  bounded {z} (hz : z ∈ upper) (x) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass ((line F x).obj X) ≤ K * (V z).mass X

variable {F : Strict C (cat 𝔻 d A)} {P : Price A.triCat}
  {V : (ι → ℂ) → Price C.triCat} {z : ι → ℂ}

lemma Preview.survey (h : Preview F P V) (n) :
    Survey d (line F ∘ (grid ι n).level) P (V ∘ (zoom ι n).symm.param) (drift d) where
  exact _ := F.exact.comp (eval_exact ..)
  complete _ := h.complete _
  continuousOn := h.continuousOn.comp (Zoom.continuous_param _).continuousOn
    (fun _ => Zoom.param_mem _)
  charge X := stamp_grid (h.charge X) n
  issue {w} hw := by
    apply Issue.simple hw
    · intro _ _ x a
      rw [← (zoom ι n).param_symm w, right_zoom]
      exact h.ge (Zoom.param_mem _ hw) _ a
    · intro _ _ x a
      rw [← (zoom ι n).param_symm w, left_zoom]
      exact h.low (Zoom.param_mem _ hw) _ a
  eval_mass hw x := h.bounded (Zoom.param_mem _ hw) _

omit [Fintype ι] [Stable C] in
lemma focus_line (n x) : (focus F n).h ⋙ tests ℤ d A x = line F ((grid ι n).level x) := by
  rw [focus,Strict.comp_h,Functor.assoc,mesh,tests,Affine.eval_res]

variable {W : (ι → ℂ) → Price (cat ℤ d A).triCat} {r : TollRate}

lemma Preview.link [Price.RelationAPI] [Price.Brody] (h : Preview F P V)
    (w : Forecast d (tests ℤ d A) P W r) (hz : z ∈ upper) (n) :
    Link (V z) (W ((zoom ι n).param z)) (focus F n).h (slippage d ((zoom ι n).param z)) := by
  have s : Stitch (C := C.triCat) (line F ∘ (grid ι n).level) (tests ℤ d A) P P (focus F n).h := by
    intro x X
    rw [Function.comp_apply,← focus_line]
    exact Tuned.refl ..
  simpa only [Function.comp_apply,Zoom.symm_param] using
    s.link (h.survey n) w ((zoom ι n).param_mem hz)

abbrev loss (d : ι → ℕ) (z : ι → ℂ) (n) := slippage d ((zoom ι n).param z)

lemma tends (d) (hz : z ∈ upper) : Tendsto (loss d z) atTop (𝓝 0) := by
  unfold loss slippage
  simpa using tendsto_finsetSum Finset.univ (fun i _ => tendsto_const_nhds.div_atTop
    (a := (Price.brody (dim d) + d i) * drift d i) (height hz i))

lemma small (d) (hz : z ∈ upper) {e : ℝ} (pos : 0 < e) :
    ∀ᶠ n in atTop, loss d z n < e := (tends d hz).eventually (gt_mem_nhds pos)

lemma loss_continuousAt (d) (hz : z ∈ upper) (n) :
    ContinuousAt (fun w => loss d w n) z := by
  have c : ContinuousAt (slippage d) ((zoom ι n).param z) :=
    tendsto_finsetSum _ (fun i _ => continuousAt_const.div
      (Complex.continuous_im.comp (continuous_apply i)).continuousAt
      ((zoom ι n).param_mem hz i).ne')
  exact c.comp (zoom ι n).continuous_param.continuousAt

namespace Preview

variable [Price.RelationAPI] [Price.Brody]

lemma eventual (h : Preview F P V) (w : Forecast d (tests ℤ d A) P W r)
    (hz : z ∈ upper) {e : ℝ} (pos : 0 < e) :
    ∀ᶠ n in atTop, MeshMatch (V z) (W ((zoom ι n).param z)) (focus F n).h e := by
  filter_upwards [small d hz (lt_min pos (by norm_num : (0:ℝ)<1/4))] with n s
  exact (h.link w hz n).matching (slippage_nonneg d (Zoom.param_mem _ hz)) s.le

variable [ForecastAPI]

lemma display {D : DGCat.{0}} [Stable D]
    {G : Strict D (cat 𝔻 d A)} {U}
    (h : Preview F P V) (k : Preview G P U)
    (pc : P.Complete) (hz : z ∈ upper) (J : Strict C D) (sq : G.comp J = F) :
    (V z).Display (U z) J.h := by
  subst F
  have w := meshForecast d ⟨P,pc⟩
  have t (e : ℝ) (pos : 0 < e) :=
    ((h.eventual w hz pos).and (k.eventual w hz (show (0:ℝ)<1 by norm_num))).exists
  refine Price.Sends.display ⟨?_,?_⟩ J.exact (h.complete z).regular ?_
  · intro p X a
    rw [sub_zero,Price.ge_iff_r]
    intro q l
    obtain ⟨e,pos,r⟩ := exists_between (sub_pos.mpr l)
    obtain ⟨_,f,g⟩ := t e pos
    exact (U z).ge_iff_r.mp (g.of_ge le_rfl (f.sends.ge a)) _ (by linarith)
  · intro p X a
    rw [add_zero,Price.low_iff_r]
    intro q l
    obtain ⟨e,pos,r⟩ := exists_between (sub_pos.mpr l)
    obtain ⟨_,f,g⟩ := t e pos
    exact (U z).low_iff_r.mp (g.of_low le_rfl (f.sends.low a)) _ (by linarith)
  · intro X
    obtain ⟨_,f,g⟩ := t 1 one_pos
    rw [← g.charge,← f.charge]
    rfl

lemma unique {U} (h : Preview F P V) (k : Preview F P U)
    (pc : P.Complete) (hz : z ∈ upper) : V z = U z :=
  (h.display k pc hz (.id _) rfl).unique (k.display k pc hz (.id _) rfl)

end Preview
end OAI.NumberTheory.Langlands.Probe.Dyadic

/-!
### Existence

Construct at the probe itself. The argument of `Probe.MillPrice`
works also for this tower; here are details. The choice
of finite-mesh price doesn't matter as long as it's a Forecast.
-/

namespace OAI.NumberTheory.Langlands.Probe.Dyadic

open Filter Topology _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
  {A : DGCat.{0}} [Stable A] {P : Price A.triCat}
  {z : ι → ℂ} {r : TollRate}
  {W : (ι → ℂ) → Price (cat ℤ d A).triCat}

abbrev Accompanies (W : (ι → ℂ) → Price (cat ℤ d A).triCat) (z : ι → ℂ)
    (Q : Price (cat 𝔻 d A).triCat) : Prop :=
  (∀ n X, (W ((zoom ι n).param z)).Z ((mesh d n A).obj X) = Q.Z X) ∧
  (∀ n {e}, loss d z n < e → e ≤ 1/4 →
    MeshMatch Q (W ((zoom ι n).param z)) (mesh d n A).h e)

lemma accompanies [Price.RelationAPI] [Price.Brody]
    (w : Forecast d (tests ℤ d A) P W r) (hz : z ∈ upper)
    (t : TowerAPI) : ∃ Q, Accompanies W z Q := by
  let ε (i : ℕ) := (1/2 : ℝ)^i / 11
  have tend : Tendsto ε atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).div_const 11
  obtain ⟨n,m,b⟩ := extraction_forall_of_frequently
    (fun i => (small d hz (by positivity : 0 < ε i / 4)).frequently)
  let p : March := ⟨n,m.monotone,m.tendsto_atTop⟩
  have l (i) := w.link (step ι p i) hz
  let s : Steps (tower d p A) := {
    P i := W ((zoom ι (n i)).param z)
    complete _ := w.complete _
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
  obtain ⟨Q,q,h⟩ := t _ (milnor d p A) s
  have c (k X) : (W ((zoom ι k).param z)).Z ((mesh d k A).obj X) = Q.Z X := by
    have a : k ≤ n k := m.id_le k
    rw [← sub_mesh d a]
    exact ((w.link (sub ι a) hz).charge ((mesh d (n k) A).obj X)).trans (q k X)
  refine ⟨Q,c,fun k e g u => .of_sends ?_ (mesh d k A).exact (c k)
    ((slippage_nonneg d (Zoom.param_mem _ hz)).trans g.le) u le_rfl⟩
  obtain ⟨i,ki,lt⟩ := ((eventually_ge_atTop k).and
    (tend.eventually (gt_mem_nhds (sub_pos.mpr g)))).exists
  have a : k ≤ n i := ki.trans (m.id_le i)
  rw [← sub_mesh d a]
  refine Price.Strict.sends (Price.Strict.mono ?_ (lt_sub_iff_add_lt.mp lt).le)
  have b := (w.link (sub ι a) hz).strict
  exact {
    high := by intro _ _ v; rw [← sub_sub]; exact b.high ((h i).high v)
    low := by intro _ _ v; rw [← add_assoc]; exact b.low ((h i).low v)
  }

omit [Fintype ι] in
private lemma readout (X) (n x) :
    (tests 𝔻 d A ((grid ι n).level x)).obj X = (tests ℤ d A x).obj ((mesh d n A).obj X) := by
  rw [tests, ← Affine.eval_res]; rfl

namespace Accompanies

variable {Q : Price (cat 𝔻 d A).triCat}
    (a : Accompanies W z Q) (w : Forecast d (tests ℤ d A) P W r)
    (hz : z ∈ upper)

include a w hz

lemma bounded (x) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass ((tests 𝔻 d A x).obj X) ≤ K * Q.mass X := by
  obtain ⟨n,l,y,rfl⟩ := ((small d hz (show (0:ℝ)<1/4 by norm_num)).and (grid_cofinal x)).exists
  obtain ⟨K,pos,t⟩ := w.eval_mass ((zoom ι n).param_mem hz) y
  refine ⟨K*2,by positivity,fun X => ?_⟩
  rw [mul_assoc, readout]
  exact (t _).trans (mul_le_mul_of_nonneg_left ((a.2 n l le_rfl).cost X) pos.le)

lemma low (x) {p X} (h : Q.Low p X) :
    P.Low (p + left d z (loc x)) ((tests 𝔻 d A x).obj X) := by
  rw [Price.low_iff_r]
  intro q l
  obtain ⟨e,pos,b⟩ := exists_between (lt_min (sub_pos.mpr l) (show (0:ℝ)<1/4 by norm_num))
  obtain ⟨b,c⟩ := lt_min_iff.mp b
  obtain ⟨n,r,y,rfl⟩ := ((small d hz pos).and (grid_cofinal x)).exists
  have t := w.simple_low ((zoom ι n).param_mem hz) y ((a.2 n r c.le).sends.low h)
  rw [left_zoom] at t
  rw [readout]
  exact P.low_iff_r.mp t q (by linarith)

lemma ge (x) {p X} (h : Q.Ge p X) :
    P.Ge (p - right d z (loc x)) ((tests 𝔻 d A x).obj X) := by
  rw [Price.ge_iff_r]
  intro q l
  obtain ⟨e,pos,b⟩ := exists_between (lt_min (sub_pos.mpr l) (show (0:ℝ)<1/4 by norm_num))
  obtain ⟨b,c⟩ := lt_min_iff.mp b
  obtain ⟨n,r,y,rfl⟩ := ((small d hz pos).and (grid_cofinal x)).exists
  have t := w.simple_ge ((zoom ι n).param_mem hz) y ((a.2 n r c.le).sends.ge h)
  rw [right_zoom] at t
  rw [readout]
  exact P.ge_iff_r.mp t q (by linarith)

lemma complete [Price.DiagPeakAPI] (pc : P.Complete) : Q.Complete := by
  refine Price.Peaks.probe ?_ pc (fun x => ?_)
  · obtain ⟨n,l⟩ := (small d hz (show (0:ℝ)<1/4 by norm_num)).exists
    obtain ⟨K,_,k⟩ := w.recover_mass ((zoom ι n).param_mem hz) 0
    have := (finite_box d 0).to_subtype
    refine Price.Peaks.finite (fun x : box d 0 => corner d ((grid ι n).level x.val)) (2*K)
      (fun X e pos h => ?_)
    rw [mul_assoc]
    refine ((a.2 n l le_rfl).recover X).trans
      (mul_le_mul_of_nonneg_left (k _ _ pos ?_) (by norm_num))
    intro y hy
    change P.mass ((tests ℤ d A y).obj ((mesh d n A).obj X)) ≤ _
    rw [← readout]
    exact h ⟨y,hy⟩
  · obtain ⟨K,_,k⟩ := a.bounded w hz x
    exact ⟨⟨dim d,fun _ _ g => Thread.ge_mono _ (a.ge w hz x g)
      (sub_le_sub_left (right_le d hz _) _), fun _ _ l => P.low_mono (a.low w hz x l)
      (add_le_add le_rfl (left_le d hz _))⟩,K,k⟩

end Accompanies

theorem existence [Price.RelationAPI] [Price.Brody] [Price.DiagPeakAPI] [ForecastAPI]
    (t : TowerAPI) (pc : P.Complete) : ∃ V, Preview (.id (cat 𝔻 d A)) P V := by
  classical
  let W := meshPrice d ⟨P,pc⟩
  have w : Forecast d (tests ℤ d A) P W (rate d) := meshForecast d ⟨_,pc⟩
  have q (z : ι → ℂ) : ∃ Q, (z ∈ upper → Accompanies W z Q) ∧ Q.Complete := by
    by_cases hz : z ∈ upper
    · obtain ⟨_,a⟩ := accompanies w hz t
      exact ⟨_,fun _ => a,a.complete w hz pc⟩
    · have hi : (fun _ : ι => Complex.I) ∈ upper (ι := _) := by intro; simp
      obtain ⟨_,a⟩ := accompanies w hi t
      exact ⟨_,fun h => (hz h).elim,a.complete w hi pc⟩
  choose V a c using q
  refine ⟨V, {
    complete := c
    ge hz x := (a _ hz).ge w hz x
    low hz x := (a _ hz).low w hz x
    bounded hz := (a _ hz).bounded w hz
    continuousOn := ?_
    charge := ?_ }⟩
  · intro z hz
    obtain ⟨n,l⟩ := (small d hz (show (0:ℝ)<1/4 by norm_num)).exists
    refine ((a _ hz).2 n l le_rfl).tendsto
      (w.continuousOn.comp (zoom ι n).continuous_param.continuousOn
        (fun _ => Zoom.param_mem _) z hz) ?_
    filter_upwards [(loss_continuousAt d hz n).continuousWithinAt.eventually
      (gt_mem_nhds l), self_mem_nhdsWithin] with y b hy
    exact (a _ hy).2 n b le_rfl
  · intro X
    refine of_grid_stamp (fun n => ?_)
    obtain ⟨p,b,f,g⟩ := w.charge ((mesh d n A).obj X)
    refine ⟨p,b,fun x => ?_,fun z hz => ?_⟩
    · change P.Z ((tests 𝔻 d A _).obj X) = _
      rw [readout]
      exact f x
    · rw [Function.comp_apply,← (a _ (Zoom.param_mem _ hz)).1 n,Zoom.param_symm]
      exact g z hz

end OAI.NumberTheory.Langlands.Probe.Dyadic

/-!
# Dyadic probe recovery

Phase endpoints and mass are recovered from small dyadic boxes around a test point.
-/

namespace OAI.NumberTheory.Langlands.Probe.Dyadic

open Filter Topology _root_.CategoryTheory DG

variable {ι : Type}

lemma shift_tends (j : ι → ℤ) :
    Tendsto (fun n => (grid ι n).level j) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr (fun i => tendsto_subtype_rng.mpr ?_)
  change Tendsto _ _ (𝓝 (0 : ℚ))
  simpa only [Function.comp_def,grid_apply,unitStep_val] using
    (tendsto_const_nhds (x := (j i : ℚ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℚ)<2))

variable [Fintype ι] {d : ι → ℕ}

lemma shift_add (d : ι → ℕ) (u : (ι → ℤ) → (ι → ℤ)) {B : (ι → 𝔻) → Prop} {y}
    (b : ∀ᶠ x in 𝓝 y, B x) :
    ∀ᶠ n in atTop, ∃ i, (grid ι n).level i = y ∧ ∀ j ∈ box d 0, B ((grid ι n).level (i+u j)) := by
  have h : ∀ᶠ n in atTop, ∀ j ∈ box d 0, B (y + (grid ι n).level (u j)) :=
    (box_finite d 0).eventually_all.mpr (fun j _ => by
      have t := (tendsto_const_nhds (x := y)).add (shift_tends (u j))
      rw [add_zero] at t
      exact t.eventually b)
  filter_upwards [grid_cofinal y,h] with n hy hh
  obtain ⟨i,rfl⟩ := hy
  refine ⟨i,rfl,fun j hj => ?_⟩
  have : (grid ι n).level (i+u j) = (grid ι n).level i + (grid ι n).level (u j) := by
    ext1
    simp only [Pi.add_apply,grid_apply,map_add]
  rw [this]
  exact hh j hj

namespace Preview

variable {C A : DGCat.{0}} [Stable C] [Stable A]
variable {F : Strict C (cat 𝔻 d A)} {P : Price A.triCat}
    {V : (ι → ℂ) → Price C.triCat} {z : ι → ℂ}

set_option backward.isDefEq.lazyProjDelta false

variable [Price.RelationAPI] [Price.Brody] [ForecastAPI]

lemma recover_ge (h : Preview F P V) (pc : P.Complete) {p X}
    (hz : z ∈ upper) (y) (b : ∀ᶠ x in 𝓝 y, P.Ge p ((line F x).obj X)) :
    (V z).Ge (p - left d z (loc y)) X := by
  have w := meshForecast d ⟨P,pc⟩
  obtain ⟨n,mm,i,rfl,c⟩ :=
    ((h.eventual w hz (show (0:ℝ)<1 by norm_num)).and (shift_add d (-·) b)).exists
  rw [← left_zoom]
  apply mm.of_ge le_rfl
  apply (w.redeem ((zoom ι n).param_mem hz)).ge
  intro j hj
  have a := c j hj
  rw [← sub_eq_add_neg,← focus_line] at a
  exact Thread.ge_mono P a (sub_le_self _ (toll_nonneg hj))

lemma recover_low (h : Preview F P V) (pc : P.Complete) {p X}
    (hz : z ∈ upper) (y) (b : ∀ᶠ x in 𝓝 y, P.Low p ((line F x).obj X)) :
    (V z).Low (p + right d z (loc y)) X := by
  have w := meshForecast d ⟨P,pc⟩
  obtain ⟨n,mm,i,rfl,c⟩ :=
    ((h.eventual w hz (show (0:ℝ)<1 by norm_num)).and (shift_add d id b)).exists
  rw [← right_zoom]
  apply mm.of_low le_rfl
  apply (w.redeem ((zoom ι n).param_mem hz)).low
  intro j hj
  have a := c j hj
  rw [← focus_line] at a
  exact P.low_mono a (le_add_of_nonneg_right (toll_nonneg hj))

lemma recover_mass (h : Preview F P V) (pc : P.Complete)
    (hz : z ∈ upper) :
    ∃ (s : Finset (ι → 𝔻)) (K : ℝ), 0 < K ∧ ∀ (X : C.triCat) (e : ℝ),
      0 ≤ e → (∀ x ∈ s, P.mass ((line F x).obj X) ≤ e) →
      (V z).mass X ≤ K * e := by
  have w := meshForecast d ⟨P,pc⟩
  obtain ⟨n,mm⟩ := (h.eventual w hz (show (0:ℝ)<1 by norm_num)).exists
  obtain ⟨K,k,t⟩ := w.recover_mass ((zoom ι n).param_mem hz) 0
  let l := (box_finite d 0).image (grid ι n).level
  refine ⟨l.toFinset,2*K,by positivity,fun X e he b => ?_⟩
  rw [mul_assoc]
  apply (mm.recover _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply t _ _ he
  intro j hj
  have a := b ((grid ι n).level j) (l.mem_toFinset.mpr ⟨_,hj,rfl⟩)
  rw [← focus_line] at a
  exact a

end Preview
end OAI.NumberTheory.Langlands.Probe.Dyadic

namespace OAI.NumberTheory.Langlands.Probe.Dyadic
open _root_.CategoryTheory DG
variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {C A : DGCat.{0}} [Stable C] [Stable A]
variable {F G : Strict C (cat 𝔻 d A)} {P : Price A.triCat}
  {V : (ι → ℂ) → Price C.triCat}

/-- Recognition depends only on the line evaluations, even up to non-functorial
isomorphism. Thus uniqueness applies across different pencil diagrams. -/
lemma Preview.restrict_iso (h : Preview F P V)
    (e : ∀ x X, (line F x).obj X ≅ (line G x).obj X) :
    Preview G P V where
  complete := h.complete
  continuousOn := h.continuousOn
  charge X := by
    rw [← funext (fun x => P.Z_iso (e x X))]
    exact h.charge X
  ge hz x g _ ha := P.high_iso (h.ge hz x g ha) (e _ _)
  low hz x g := P.low_iso (h.low hz x g) (e _ _)
  bounded hz x := by
    obtain ⟨K,hK,b⟩ := h.bounded hz x
    exact ⟨_,hK,fun X => by rw [← P.mass_iso (e x X)]; exact b X⟩

end OAI.NumberTheory.Langlands.Probe.Dyadic
