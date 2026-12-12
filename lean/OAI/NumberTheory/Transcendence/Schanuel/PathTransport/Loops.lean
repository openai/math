module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Approximation
import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Cost
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.JetBounds

/-!
# Construction of loop approximations

The error estimates for individual steps yield the required approximation to the
matrix product around the loop.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Holonomy Matrix Calibration Filter Topology Speed PathCalibration
open scoped Kronecker Matrix.Norms.L2Operator

variable {p : Plan} {f : SelectedScales p} {P : Pole} {d : ℕ} {ι : Type}
  [Fintype ι] [DecidableEq ι]

/-! ## Both ends of a travel, with and without arc evaluation -/

def tipEval (X : Vertex P ι) (s : ℂ) (k : Coord ι) : Tip P :=
  (X.eval s k, X.slope k)

omit [Fintype ι] [DecidableEq ι] in
theorem tendsto_tipEval {A : Type*} {l : Filter A}
    {X : A → Vertex P ι} {x} (hx : Tendsto X l (𝓝 x))
    {s} (hs : Tendsto s l (𝓝 0)) (k) :
    Tendsto (fun i => tipEval (X i) (s i) k) l (𝓝 (x.tip k)) :=
  (tendsto_pi_nhds.mp (Vertex.tendsto_eval hx hs) k).prodMk_nhds
    (tendsto_pi_nhds.mp hx.snd_nhds k)

namespace View

variable (v : View f P ι d)

theorem stitch {m n j} (t : Travel v.X m n j) :
    ∃ h : ℝ, 1 ≤ h ∧ ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      Stitch h ((m.post (v.on i b)).tip (j,true)) ((n.post (v.on i b)).tip (j,true)) ∧
      Stitch h (tipEval (m.post (v.on i b)) (v.z i b) (j,true))
        (tipEval (n.post (v.on i b)) (v.z i b) (j,true)) := by
  obtain ⟨h,hh,ht⟩ := t.short
  exact ⟨h, hh,
    (((Vertex.cont_tip _).continuousAt.tendsto.comp (v.tendsto_post m)).prodMk_nhds
      ((Vertex.cont_tip _).continuousAt.tendsto.comp (v.tendsto_post n)) |>.eventually ht).and
    (((tendsto_tipEval (v.tendsto_post m) v.tendsto_z _).prodMk_nhds
      (tendsto_tipEval (v.tendsto_post n) v.tendsto_z _)).eventually ht)⟩

noncomputable abbrev peg (m : Port P ι) (j : ι) (i b) :=
  mark d (v.B (f.n i)) (Calibration.Site b) j ((v.node m).actual i b (j,true))

noncomputable abbrev pegArc (m : Port P ι) (j : ι) (i b) :=
  markedTip d (v.B (f.n i)) (Calibration.Site b) j (m.post (v.on i b))

section
variable [HasMarkedCover]

theorem peg_arc (m : Port P ι) (j : ι) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (v.pegArc m j i b).atZ (v.z i b) = v.peg m j i b :=
  (v.sees m).mono fun a hx =>
    (mark_go d (v.B (f.n a.1)) (Calibration.Site a.2) j (hx.atDot (j,true))).symm

theorem peg_move {m n : Port P ι} {j i b h}
    (t : Stitch h (tipEval (m.post (v.on i b)) (v.z i b) (j,true))
        (tipEval (n.post (v.on i b)) (v.z i b) (j,true))) :
    (v.peg m j i b).move (v.peg n j i b).z = v.peg n j i b :=
  (mark_go _ _ _ j t.sees).symm.trans (congrArg _ t.go)

end

/-! ## Arc budget -/

theorem room (h : ℝ) :
    ∀ᶠ n in p.U,
      10*h ≤ 4*v.w.S n / 5 ∧
      ∀ᶠ b in cloud,
        p.t n b * (1000*h*(v.D n b : ℝ) +
          (5*h-4*v.w.S n / 5) * ((v.M n b : ℝ)+1)) ≤ -v.precision := by
  have g : Tendsto (fun n => 1000*h*(v.η / H p n)) p.U (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := v.η)).div_atTop (H_grows p)).const_mul (1000*h)
  filter_upwards [v.w.S_grows.eventually (eventually_ge_atTop (20*h)),
    g.eventually (gt_mem_nhds v.precise)] with n hn kn
  have s := v.w.S_pos n
  refine ⟨by linarith, ?_⟩
  have g₂ := (((v.modes n).lim.const_mul (1000*h)).add
    (((v.degree_lim n).add (p.t_small n)).const_mul (5*h-4*v.w.S n / 5)))
  rw [add_zero] at g₂
  have gap : 1000*h*(v.η / H p n) + (5*h-4*v.w.S n / 5) *
      (4*v.precision / v.w.S n) < -v.precision := by
    calc
      _ < v.precision + (-v.w.S n / 2) * (4*v.precision / v.w.S n) :=
        add_lt_add_of_lt_of_le kn (mul_le_mul_of_nonneg_right (by linarith) (v.degree_pos n).le)
      _ = _ := by field_simp; ring
  filter_upwards [g₂.eventually (ge_mem_nhds gap)] with b hb
  exact le_trans (by ring_nf; exact le_rfl) hb

/-! ## Travel estimates -/

variable [HasMarkedCover]

noncomputable abbrev exactOp (i : f.I) (e : Leg (Port P ι) d ι) :=
  e.matrix v.B v.D v.node i

theorem error_travel (kit : Meromorphic.TransportEstimates.{0}) {m n j} (t : Travel v.X m n j) :
    ∀ᶠ i in f.V, Leakage.Bound (p.sky (f.n i))
      (fun b => v.shadow i (.travel m n j) b - v.exactOp i (.travel m n j) b)
      (-v.precision) := by
  obtain ⟨h,hh,g⟩ := v.stitch t
  filter_upwards [g,f.eventually (v.room h),v.peg_arc m j,v.peg_arc n j]
    with i ti r e e'
  obtain ⟨B,_,k⟩ := kit.bounds (cover_deg_pos P d (v.B (f.n i))) h h hh
  refine Leakage.bound_exp_with_cost B _ ?_ r.2
  filter_upwards [ti,e,e'] with b t a a'
  have h := (k _).arc (v.pegArc m j i b) (v.pegArc n j i b)
    (v.D (f.n i) b) (v.M (f.n i) b) t.1.src t.1.dst t.1.slope t.1.slope'
    _ r.1 (v.z i b) (Phase.norm_z_le (v.w.S_pos _).le _)
  rw [a, a', add_assoc] at h
  exact h

theorem traces_travel (kit : Meromorphic.TransportEstimates.{0}) {m n j} (t : Travel v.X m n j) :
    ∀ᶠ i in f.V, ExpClose (p.sky (f.n i))
      (v.exactOp i (.travel m n j)) (fun _ => 1) := by
  obtain ⟨h,hh,g⟩ := v.stitch t
  filter_upwards [g] with i ti
  have a := (v.modes (f.n i)).tuned v.pos
  have b := a.short_bound (p := v.peg m j i) (q := v.peg n j i)
    kit (cover_deg_pos ..) hh (ti.mono fun _ k => k.2.src)
    (ti.mono fun _ k => k.2.gap) (ti.mono fun _ k => v.peg_move k.2)
  refine ExpClose.of_error ?_ (Leakage.bound_one _) b
  rw [neg_mul, neg_div]
  exact neg_lt_zero.mpr (div_pos (mul_pos (by linarith) a.1) a.2.1)

/-! ## Tracing the itinerary -/

noncomputable def wish (i : f.I) (e : Leg (Port P ι) d ι) :
    wireMats d ι v.B v.D (f.n i) :=
  fun b => 1 ⊗ₖ (e.ideal (v.B (f.n i)) (Calibration.Site b)).pmat ℂ

omit [HasMarkedCover] in
theorem wish_travel (i m n j) :
    v.wish i (.travel m n j) = (fun _ => 1) := by
  funext b
  simp only [wish, Leg.ideal, Equiv.pmat_one, one_kronecker_one]

structure Tested (i : f.I) (e : Leg (Port P ι) d ι) : Prop where
  track : ExpApprox (p.sky (f.n i)) (v.shadow i e) (v.exactOp i e) (-v.R)
  trace : ExpClose (p.sky (f.n i)) (v.shadow i e) (v.wish i e)

omit [HasMarkedCover] in
theorem Tested.perm (i e) (h : v.shadow i e = v.wish i e)
    (h' : v.exactOp i e = v.wish i e) :
    v.Tested i e := by
  have b : Leakage.Bound (p.sky (f.n i)) (v.wish i e) 0 :=
    bound_mode_pmat _ _ _
  constructor
  · rw [h,h']
    exact ExpApprox.refl b
  · rw [h]
    exact ExpClose.refl b

omit [HasMarkedCover] in
theorem eval_perm {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (g : Equiv.Perm β) (z : ℂ) :
    ((1 : Matrix α α (Polynomial ℂ)) ⊗ₖ g.pmat _).map (Polynomial.eval z) =
      1 ⊗ₖ g.pmat ℂ := by
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr,
    show Polynomial.eval z = Polynomial.evalRingHom z by rfl,
    Equiv.pmat_map, Equiv.pmat_prodCongr, Equiv.pmat_refl]

theorem tested (kit : Meromorphic.TransportEstimates.{0}) {e : Leg (Port P ι) d ι}
    (h : e.Valid v.X) :
    ∀ᶠ i in f.V, v.Tested i e := by
  cases e with
  | travel m n j =>
    filter_upwards [v.error_travel kit h, v.traces_travel kit h]
      with i err tr
    have k := ExpApprox.of_error (neg_nonpos.mpr v.precise.le) tr.left err
    refine ⟨k.mono (neg_le_neg (le_max_left ..)), ?_⟩
    rw [wish_travel]
    exact (k.traces (neg_lt_zero.mpr v.precise)).trans tr
  | pull m u c =>
    exact Eventually.of_forall fun i =>
      Tested.perm v i _ (funext fun _ => eval_perm _ _) rfl
  | reflect m =>
    exact Eventually.of_forall fun i =>
      Tested.perm v i _ (funext fun _ => eval_perm _ _) rfl

theorem runs [Curves.ProGalois] (sheetTransport : Meromorphic.TransportEstimates.{0}) (height : Meromorphic.HeightEstimates.{0})
    {l : List (Leg (Port P ι) d ι)} (h : Pattern v.X l) :
    Runs f v.w d v.B v.D v.R v.X v.tw (v.program l) Port.origin l v.s v.θ v.node := by
  refine ⟨v.root, v.fast, fun e he => v.allowed (h.valid e he), ?_⟩
  have t : ∀ᶠ i in f.V, ∀ e ∈ l, v.Tested i e :=
    (eventually_all_finite l.finite_toSet).mpr fun e he => v.tested sheetTransport (h.valid e he)
  filter_upwards [t, v.run height h] with i t r
  refine ⟨v.whole i l, (fun e he => (t e he).track.right.moderate),
    expApprox_prod l (fun e he => (t e he).track), ?_, r⟩
  have g := expClose_prod_pmat (a := v.shadow i)
    (e := fun j b => j.ideal (v.B (f.n i)) (Calibration.Site b))
    l (fun e he => (t e he).trace)
  simp only [h.ideal] at g
  exact g

end View

public theorem LoopApproximation.of_estimates [Curves.ProGalois] [HasMarkedCover]
    (sheetTransport : Meromorphic.TransportEstimates.{0}) (height : Meromorphic.HeightEstimates.{0}) : LoopApproximation where
  walk {p f P ι} _ _ {d B X tw} w band seed := by
    obtain ⟨Y,Z,g⟩ := seed
    obtain ⟨l,h⟩ := weave d X
    refine ⟨_, Port.origin, l, h.walkValid, fun η pos R => ?_⟩
    let j : Job f P ι d := ⟨X,w,B,band,tw,Y,Z,g,η,pos,R⟩
    refine ⟨j.D,j.program l,j.modes,j.usable height l,fun s θ => ?_⟩
    let v : View f P ι d := ⟨j,s,θ⟩
    exact ⟨v.node,v.runs sheetTransport height h⟩

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
