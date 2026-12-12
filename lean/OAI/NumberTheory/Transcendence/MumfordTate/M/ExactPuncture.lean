module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactHolonomy
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Chart around a cusp

For a chart with a limit for the logarithmic connection, compute local
monodromy characteristic polynomials.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open scoped Matrix.Norms.Operator

variable {B : L.Base} {n : Type} [Fintype n] [DecidableEq n]
  {J : Journey B n} {N : Potential B n}

open Path.Homotopic.Quotient Metric in
/-- A global branch over a convex parameter domain, realizing given
continuation along a path lifting to that domain. -/
theorem Journey.Runs.branch (h : J.Runs N)
    {s : Set ℂ} (ho : IsOpen s) (hc : Convex ℝ s)
    {f : ℂ → ℂ} {G : ℂ → Matrix n n ℂ}
    (hf : ∀ z ∈ s, f z ∈ B.plane ∧ ∃ d, HasDerivAt f d z ∧
      ∀ r : Route B, r.z = f z → d • N r = G z)
    (r : Route B) {x : B.plane} (p : Path r.x x)
    {u v : s} (q : Path u v) (hp : ∀ t, (p t : ℂ) = f (q t)) :
    ∃ Y : ℂ → GL n ℂ,
      Y u = J.P r ∧ Y v = J.P ⟨x, r.path.trans (.mk p)⟩ ∧
      ∀ z ∈ s, HasDerivAt (fun w => (Y w).val) (-(G z * (Y z).val)) z := by
  classical
  have hfc : ContinuousOn f s := fun z hz =>
    (hf z hz).2.choose_spec.1.continuousAt.continuousWithinAt
  let F : C(s, B.plane) := ⟨fun z => ⟨f z, (hf z z.prop).1⟩, hfc.domRestrict.subtype_mk _⟩
  have hu : r.x = F u := Subtype.ext (by simpa using! hp 0)
  have hv : x = F v := Subtype.ext (by simpa using! hp 1)
  rcases r with ⟨y, p₀⟩
  change y = _ at hu
  subst y x
  obtain rfl : p = q.map F.continuous := Path.ext (funext fun t => Subtype.ext (hp t))
  let path (z w : s) := segPath z w (hc.segment_subset z.prop w.prop)
  let r (z : s) : Route B := ⟨_, p₀.trans ((path u z).map F)⟩
  refine ⟨fun z => if hz : z ∈ s then J.P (r ⟨z,hz⟩) else 1, ?_, ?_, fun z hz => ?_⟩
  · simp [r, path]
  · simp only [dite_eq_left v.prop]
    dsimp only [r, Subtype.coe_eta]
    rw [πpath.allEq_of_convex hc (path u v) (.mk q), mk_map]
  obtain ⟨d, hd, he⟩ := (hf z hz).2
  let a : s := ⟨z,hz⟩
  have t := h (r a)
  rw [show (r a).z = f z from rfl] at t
  have k := t.scomp z hd
  rw [smul_neg, ← Matrix.smul_mul, he (r a) rfl] at k
  simp only [dite_eq_left hz]
  refine k.congr_of_eventuallyEq ?_
  obtain ⟨ε, hε, hε'⟩ := isOpen_iff.mp (isOpen_U _) _ (F a).prop
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp
    (hd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε))
  filter_upwards [ho.mem_nhds hz, ball_mem_nhds z hδ] with w hw hwδ
  let b : s := ⟨w,hw⟩
  have e : (path a b).map F = direct (F a) (F b) := by
    dsimp only [path]
    rw [segPath, ← mk_map]
    refine eq_direct (convex_ball ..) hε' fun t => ?_
    exact hδ' ((convex_ball ..).segment_subset (mem_ball_self hδ) hwδ
      (segPathRep_mem (x := a) (y := b) _ t))
  rw [dite_eq_left hw, Function.comp_apply, Route.near]
  rw [show toU B.poles (f w) = F b from toU_coe (F b)]
  dsimp only [r]
  rw [← e, trans_assoc, ← πpath.map_trans,
    πpath.allEq_of_convex hc ((path u a).trans (path a b)) (path u b)]

/-- A chart around a puncture, with a connection with log residue R. -/
def LogChart (N : Potential B n) (coord : B.plane → ℂ) (R : Matrix n n ℂ) : Prop :=
  Continuous coord ∧ (∀ x, coord x ≠ 0) ∧
    ∃ (f : ℂ → ℂ) (G : ℂ → Matrix n n ℂ),
    (∀ x, f (coord x) = (x : ℂ)) ∧ Tendsto G (𝓝[≠] 0) (𝓝 R) ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t ∈ B.plane ∧ ∃ d, HasDerivAt f d t ∧
      ∀ r : Route B, r.z = f t → (t * d) • N r = G t

/-- `M` has charpoly like monodromy of winding `k` at a
log point with residue `R`. -/
def Wind (R : Matrix n n ℂ) (M : Matrix n n ℤ) (k : ℤ) : Prop :=
  (M.map (algebraMap ℤ ℂ)).charpoly =
    (NormedSpace.exp ((-((k : ℂ) * tatePeriod)) • R)).charpoly

theorem LogChart.wind {coord : B.plane → ℂ} {R : Matrix n n ℂ}
    (h : LogChart N coord R) (ht : J.Travels) (hr : J.Runs N) :
    (∃ M, Wind R M 1) ∧
    ∃ d > 0, ∀ (r : Route B) (p : Path r.x r.x),
      (∀ t, ‖coord (p t)‖ < d) →
      ∃ k, Wind R (J.mon ((r.path.trans (.mk p)).trans r.path.symm)) k := by
  obtain ⟨hc, hn, f, G, hinv, hG, hf⟩ := h
  have he : Tendsto Complex.exp (comap Complex.re atBot) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Complex.tendsto_exp_comap_re_atBot,
      Eventually.of_forall Complex.exp_ne_zero⟩
  obtain ⟨a,ha⟩ := eventually_atBot.1 (eventually_comap.mp (he.eventually hf))
  let F := f ∘ Complex.exp
  let s := {z : ℂ | z.re < a}
  have hF : ∀ z ∈ s, F z ∈ B.plane ∧ ∃ d, HasDerivAt F d z ∧
      ∀ r : Route B, r.z = F z → d • N r = (G ∘ Complex.exp) z := by
    intro z hz
    obtain ⟨hz', d, hd, he'⟩ := ha _ (le_of_lt hz) _ rfl
    refine ⟨hz', _, hd.comp z (Complex.hasDerivAt_exp z), ?_⟩
    rw [mul_comm]
    exact he'
  have key (r : Route B) (p : Path r.x r.x) {u v : s} (q : Path u v)
      (hp : ∀ t, (p t : ℂ) = F (q t)) (k : ℤ) (hv : (v : ℂ) = u + (k : ℂ) * tatePeriod) :
      Wind R (J.mon ((r.path.trans (.mk p)).trans r.path.symm)) k := by
    obtain ⟨Y,Yu,Yv,hY⟩ := hr.branch (open_re_lt a) (convex_re_lt a) hF r p q hp
    have hτ : ((k : ℂ) * tatePeriod).re = 0 := by simp [tatePeriod]
    have e := periodic_charpoly hY (hG.comp he) hτ
      (fun z => by simp [Complex.exp_add, Complex.exp_int_mul]) u.prop
    rw [← hv, Yu, Yv] at e
    rw [Wind, ← e]
    congr 1
    symm
    rw [Groups.gl_inv_mul_eq]
    rw [← ht, pre, Path.Homotopic.Quotient.trans_assoc]
    simp
  constructor
  · obtain ⟨b,hb⟩ := exists_lt a
    let u : s := ⟨(b : ℂ), by simpa [s]⟩
    let v : s := ⟨(b : ℂ) + tatePeriod, by simpa [s, tatePeriod]⟩
    let q := segPathRep u v ((convex_re_lt a).segment_subset u.prop v.prop)
    let φ (z : s) : B.plane := ⟨F z, (hF z z.prop).1⟩
    have hφ : Continuous φ := by
      have t : ContinuousOn F s := fun z hz =>
        (hF z hz).2.choose_spec.1.continuousAt.continuousWithinAt
      exact t.domRestrict.subtype_mk _
    have eq : φ u = φ v := Subtype.ext (by simp [φ, u, v, F, Complex.exp_add])
    let r : Route B := ⟨φ u, direct ..⟩
    exact ⟨_,key r ((q.map hφ).cast rfl eq) q (fun _ => rfl) 1 (by simp [u,v])⟩
  refine ⟨Real.exp a, Real.exp_pos _, fun r p hp => ?_⟩
  let q₀ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨coord (p t), hn _⟩,(hc.comp p.continuous).subtype_mk _⟩
  let z := Complex.log (coord (p 0))
  have hz : q₀ 0 = ⟨Complex.exp z, z.exp_ne_zero⟩ := Subtype.ext (Complex.exp_log (hn _)).symm
  let w := Complex.isCoveringMap_exp.liftPath q₀ z hz
  have e (t) : Complex.exp (w t) = coord (p t) :=
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts q₀ z hz) t)
  let W (t) : s := ⟨w t, Real.exp_lt_exp.mp (by
    rw [← Complex.norm_exp, e]; exact hp t)⟩
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (w 1) = Complex.exp (w 0) by simp [e])
  let q : Path (W 0) (W 1) :=
    ⟨⟨W,w.continuous.subtype_mk _⟩, rfl, rfl⟩
  refine ⟨k,key r p q (fun t => ?_) k hk⟩
  change _ = f (Complex.exp (w t))
  rw [e, hinv]

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
