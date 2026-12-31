module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Patch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Kit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Act
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Wins
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Realized
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.VisitFacts
import OAI.NumberTheory.Langlands.Tune
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps

/-!
# Tweening a cue

Uniform continuity under row retiming. Quantitative physical patch theorem
controls the velocity error in grading, via macro-ray distance, without
requiring these velocity pairs to have been specifically selected.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {f : Farm P U} {y : f.State} {v : Visit y} {n : ℕ}

open Gr

lemma tween [VelocityKit] {d e : v.Movie} (s : Star U d) (s' : Star U e) {ε}
    (h : ∀ᶠ i in U.f, dist (v.anchor i + d i) (v.anchor i + e i) ≤ ε) :
    Tween v d e ε where
  star := s
  star' := s'
  vel g _ _ l t := by
    have a := angular v.anchor (s.approx.tame t.mass) (s'.approx.tame t.mass)
    refine (t.le_rayDist s.approx s'.approx l.around zero_lt_one (a.distance.inner 1)).trans
      (le_of_tendsto (a.distance.inner 1) ?_)
    have one i (x : Score2 (v.Air i)) : x.scale 1 = x :=
      Score2.toScore_injective (by simp)
    simpa [Bins.rayDist, one] using h

variable [VelocityKit] [Realizable]

/-- Row pair pane-wise related by a scalar correction. -/
def Visit.Retimes (v : Visit y) (δ : ℝ) (r r' : v.cal.Row) :=
  ∀ᶠ i in U.f, ∀ j, ∃ c, P.Coeff (f i).m 1 c ∧ ‖P.σ c - 1‖ ≤ δ ∧
    r' ⟨i,j⟩ = P.red (f i).m c • r ⟨i,j⟩

lemma Cue.Valid.tweenRows (u : f.Healthy) {q : Cue y} (ok : q.Valid) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (v : Visit y), v.Good → ∀ (r r' : v.cal.Row), v.Retimes δ r r' →
      Tween v (q.read v r) (q.read v r') ε := by
  obtain ⟨n,hn,w,d⟩ := ok
  obtain ⟨δ,hd,N,p⟩ := (Realizable.package P.setup P.ι).patch
    (by simpa using hn) (wireLevel n) q.b w ε he
  refine ⟨δ,hd,?_⟩
  intro v hv r r' g
  apply tween (d.star u hv r) (d.star u hv r')
  filter_upwards [d.read hv r, d.read hv r', (u.toFit.valid hv).eventually,
    f.fits n, u.ok, f.lim_k.eventually (eventually_ge_atTop N), v.modest, g]
    with i orig new hi l ui k m gi
  rw [orig, new, Visit.anchor, Visit.copy, Visit.copy, (y i).dist_print ui l]
  refine p (v.date i) k hi (fun j => r ⟨i,j⟩) (fun j => r' ⟨i,j⟩) ?_
  intro j
  obtain ⟨c,hc,t,eq⟩ := gi j
  exact ⟨c,m c hc,t,eq⟩

omit [VelocityKit] [Realizable] in
/-- Uniform row alias for a local timestamp change. -/
lemma Farm.Fit.retime (h : f.Fit) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ i in U.f, ∀ b a x, |x - (f i).stamp a| ≤ δ →
      ∃ c, P.Coeff (f i).m 1 c ∧ ‖P.σ c - 1‖ ≤ ε ∧
        P.raw (f i).m b x ((f i).code a) = P.red (f i).m c • (f i).row b a := by
  let r := min 0.5 (ε/4)
  obtain ⟨δ,hd,g⟩ := P.valid.uniform_fac r (by unfold r; positivity)
  refine ⟨min δ 1, by positivity, ?_⟩
  filter_upwards [h.often, f.ready, f.lim_m.eventually g] with i hi p gi b a x hx
  let s := (f i).stamp a
  let F := P.fac (f i).m b s
  obtain ⟨c,hc,eq,raw⟩ := p.repatch b (hi.ok a)
    (y := (f i).stamp a) (by simp) (hx.trans (min_le_right ..))
  refine ⟨c,hc,?_,raw _⟩
  have hs : |F s - 1| ≤ r := gi _ _ _ (hi.ok a) (by simpa using hd.le)
  have ht : |F x - 1| ≤ r := gi _ _ _ (hi.ok a) (hx.trans (min_le_left ..))
  have lo : 0.5 ≤ ‖(F s : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (show 0.5 ≤ F s by linarith only [(abs_le.mp hs).1, show r ≤ 0.5 from min_le_left ..]).trans
      (le_abs_self _)
  have e : (P.σ c - 1) * F s = ((F x - F s : ℝ) : ℂ) := by
    rw [sub_mul, one_mul, Complex.ofReal_sub]
    exact congrArg (· - (F s : ℂ)) eq
  apply (mul_le_mul_iff_left₀ (by norm_num : (0 : ℝ) < 0.5)).mp
  apply (mul_le_mul_of_nonneg_left lo (norm_nonneg _)).trans
  rw [← norm_mul, e, Complex.norm_real, Real.norm_eq_abs]
  apply (abs_sub_le _ 1 _).trans
  rw [abs_sub_comm 1]
  linarith only [ht, hs, show r ≤ ε/4 from min_le_right ..]

omit [VelocityKit] [Realizable] in
lemma Cue.Valid.port {q : Cue y} (ok : q.Valid) :
    ∀ᶠ i in U.f, ∃ p : Port (f i).head (y i).room,
      ∀ r, q.tag i r = (f i).g.S.run p (pivot (f i).c (.refl (f i).hidden) q.b r) := by
  obtain ⟨n,_,w,e⟩ := ok
  filter_upwards [show ∀ᶠ i in U.f, _ from e] with i hi
  obtain ⟨h,eq⟩ := hi
  let p := (y i).p.prod (.refl (f i).wire)
  refine ⟨(p.trans (plug _ ((y i).kit.eye w))).trans ((y i).enlarge h), ?_⟩
  intro r
  rw [eq, Instrument.read, Rack.run_trans, Rack.run_trans,
    ← pivot_trans _ _ (y i).p]
  rfl

theorem patch : Patch where
  get := by
    intro P I U f u seed y q ok x ε he
    obtain ⟨δ,hd,g⟩ := ok.tweenRows u he
    obtain ⟨η,hy,ret⟩ := u.toFit.retime hd
    obtain ⟨C,hC,c⟩ := seed q.b q.k x ε he η hy
    refine ⟨C,hC,?_⟩
    intro B hb
    obtain ⟨t,ht⟩ := U.eventually_exists.mp (c.mp
      ((show ∀ᶠ i in U.f, _ from hb).mono fun i hi hi' => hi' _ hi))
    let r := fun i => (f i).scriptRow q.b q.k (t i)
    refine ⟨fun i a => q.tag i (r i a), ?_, ?_⟩
    · filter_upwards [ht, ok.port, u.often] with i hi hp fit
      obtain ⟨p,tag⟩ := hp
      have s := (f i).g.scene_sound fit.sound.toSlotLaw ((f i).g.box .low (B i))
      have eq : (fun a => q.tag i (r i a)) =
          fun a => (f i).g.S.run p ((f i).script q.b q.k (t i) a) :=
        funext fun a => tag _
      rw [eq, ← s.route_draw, s.route_const, Rack.ge_run]
      exact hi.2.push p
    intro v hv a
    rw [Cue.sound_eq]
    refine g v hv _ (fun z => r z.1 (a z.1 z.2)) ?_
    filter_upwards [ret,ht] with i gi hi j
    obtain ⟨c,hc,hδ,eq⟩ := gi q.b (a i j) _ (hi.1 _)
    refine ⟨c,hc,hδ,?_⟩
    unfold r Cue.row Station.scriptRow
    split
    · exact eq
    · rw [smul_zero]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
