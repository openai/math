module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.JetDress
import Mathlib.Analysis.Complex.AbsMax

/-!
# The analytic jet programming theorem

Here we show how a good call of a station (tape as designed, not
conjugated) is controlled by what the call should do in the ideal
model.

The underlying analytic continuation estimate applies to the dressed
action as we have norm bounds for it on our continuation route.
This supplies a perturbation comparison with the ideal involving rank
(the spill of dressing) and a small norm (the continuation error).
The raw station action need not be bounded.

With `JetDress` (terminal guarantee), `JetBound` (costs and bridges),
`JetTicket` (arithmetic and alphabet) and `JetDesign` (tape itself),
this gives `JetTheorem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L.Jet

open Curves Curves.Kernel Metric
open Real (exp)

open Matrix MatrixApprox
open Path.Homotopic.Quotient
open scoped Matrix.Norms.Operator Kronecker

open scoped Topology
open Filter
open Curves.Continuation (OnDisk Trail)

variable {B : Base} {R r k b H : ℝ}
variable {q : ℕ} {u : ℕ → B.Loop} {t : Tape qbar}
variable {K ρ X N L Y : ℝ} {n d m h : ℕ}
variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {P : Payload B S M} {g : Meters B S}

variable {i : ℕ} {x : B.plane}

namespace Dress

def branch (dr : Dress S M i m) (P : Payload B S M) (p : πpath B.anchor x) (z : ℂ) :=
  ev dr.left.Q z * P.branch i p z * ev dr.right.Q z

def beacon (dr : Dress S M i m) (P : Payload B S M) :
    Beacon B → (ℂ → Matrix (S (i+1) × M (i+1)) (S i × M i) ℂ)
  | .cusp _ => dr.cusp P
  | .point p => dr.branch P p


lemma edge (dr : Dress S M i m) (hp : P.Valid q) (hi : i < q)
    {v w : Beacon B} (e : Beacon.EdgeStep R v w) :
    dr.beacon P v =ᶠ[𝓝 w.center] dr.beacon P w := by
  cases e with
  | cuspStep => exact EventuallyEq.refl _ _
  | transition =>
    have hc : Base.LocalPath (.refl B.anchor) :=
      ⟨.refl _, rfl, fun _ => B.anchor_norm_lt⟩
    filter_upwards [hp.stationFn_germ hi hc] with z hz
    rw [beacon, cusp, hz]
    rfl
  | go p e =>
    filter_upwards [P.branch_next i p e.segment_subset] with z hz
    rw [beacon, branch, hz]
    rfl

namespace Valid

variable {τ : Ticket B R r k b H q u t K ρ X N d L n m Y h} {dr : Dress S M i m}
  (hd : dr.Valid τ P)
  (hp : P.Mild q m d R L g) (hi : i < q)
include hd hp hi

theorem branch_disk {p : πpath B.anchor x} {j}
    (hj : j ≤ t.depth) (sh : Short (4*R) j p) :
    OnDisk k (5*m) (x:ℂ) (dr.branch P p) := by
  have ha : AnalyticOnNhd ℂ (dr.branch P p) (closedBall x (exp (-k))) := by
    intro z hz
    obtain ⟨he,e⟩ := τ.reach_out sh.target hz
    exact ((analyticAt_op_poly z _).op_mul
      (hp.analyticAt_branch hi p (he ▸ e.segment_subset))).op_mul (analyticAt_op_poly z _)
  refine ⟨ha.differentiableOn.diffContOnCl_ball Set.Subset.rfl, fun z hz => ?_⟩
  obtain ⟨he,e⟩ := τ.reach_out sh.target (sphere_subset_closedBall hz)
  have hu := hd.hull_along hp hi (((sh.mono τ.R4pos τ.R4r le_rfl).step e).mono_length
    (by have := τ.depth; omega))
  unfold along at hu
  rw [he] at hu
  exact hu.norm_le


theorem cusp_disk {z : ℂ} (hz : ‖z‖ ≤ (B.a:ℝ)) :
    OnDisk k (5*m) z (dr.cusp P) := by
  let s := 3*(B.a:ℝ)/2
  have hs : 0 < s := by unfold s; linarith only [B.pos_real]
  have hs' : s < B.cuspR := by unfold s Base.cuspR; linarith only [B.pos_real]
  have ha := (dr.cusp_analytic hp.toValid hi).differentiableOn.mono (closedBall_subset_ball hs')
  have sub : closedBall z (exp (-k)) ⊆ closedBall 0 s :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; unfold s; linarith only [hz, τ.rad_a])
  refine ⟨ha.diffContOnCl_ball sub, fun v hv =>
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (ha.diffContOnCl_ball Set.Subset.rfl) ?_ ?_⟩
  · intro w hw
    rw [frontier_ball _ hs.ne', mem_sphere_zero_iff_norm] at hw
    obtain ⟨x,p,rfl,sh,c⟩ := τ.circle (by rw [hw]; unfold s; linarith only [B.pos_real])
      (hw.trans_lt hs')
    rw [dr.cusp_eq hp.toValid hi c]
    exact (hd.hull_along hp hi sh).norm_le
  · rw [closure_ball _ hs.ne']; exact sub (sphere_subset_closedBall hv)

theorem disk {v : Beacon B} {j} (hj : j ≤ t.depth) (hv : v.Ready R j) :
    OnDisk k (5*m) v.center (dr.beacon P v) := by
  cases v with
  | cusp z => exact hd.cusp_disk hp hi hv
  | point p => exact hd.branch_disk hp hi hj hv


theorem trail {v : ℕ → Beacon B} (hv : Beacon.Walks R (exp (-1000*k)) v t.depth (.point (u i))) :
    Trail k (5*m) t.depth (fun j => (v j).center) (fun j => dr.beacon P (v j)) :=
  ⟨fun j hj => hd.disk hp hi hj (hv.ready j hj),
    fun j hj => by rw [← dist_eq_norm, dist_comm]; exact hv.step j hj,
    fun j hj => dr.edge hp.toValid hi (hv.edge j hj)⟩

end Valid
end Dress

lemma trail_sandwich {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (t : Tape ℂ) (m i : ℕ) {z : ℕ → ℂ} {f : ℕ → ℂ → Matrix J I ℂ}
    {c : ℝ} (hf : Trail k c t.depth z f) (hk : 1 ≤ k)
    (hlen : ∀ j ≤ t.depth, t.len m j = Continuation.len m j)
    (hz : ∀ j < t.depth, t.center i j = z (t.depth - j))
    (h0 : z 0 = 0) (ha : ∀ i ≤ t.depth, ‖z i - z t.depth‖ ≤ exp k) :
    Paid (c - 90*k*m) (t.sandwichAt m i (z t.depth) (matSeries 0 (f 0)) -
      germJet m (z t.depth) (f t.depth)) := by
  have h := hf.matrix hk _ ha m
  rw [h0, zero_sub, sub_self, translateMat_eq_shiftMatrix, translateMat_eq_shiftMatrix,
    shiftMatrix_zero, one_kronecker_one, Matrix.mul_one] at h
  rw [t.sandwichAt_eq_tau m i z hlen hz h0]; exact h


lemma branch_loop (hp : P.Valid q) (hi : i < q) (p : B.Loop) :
    P.branch i p = fun z =>
      localMat (full P (i+1)).directChart z * P.letter i p p *
      localMat (full P i).directChart⁻¹ z := by
  funext z
  rw [Payload.branch, full_along, (full_valid hp hi).trans, (full_valid hp hi.le).trans,
    _root_.mul_inv_rev, full_letter, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]
  rfl

lemma Ticket.jet_branch_loop (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
    (hp : P.Valid q) (hi : i < q) (p : B.Loop) :
    germJet m B.a (P.branch i p) =
      chartJet (full P (i+1)) m * (1 ⊗ₖ P.letter i p p) * dualJet (full P i) m := by
  have a := τ.chart_self (full_valid hp hi)
  have c : AnalyticAt ℂ (fun _ : ℂ => P.letter i p p) B.a := analyticAt_const
  have b := (τ.chart_self (full_valid hp hi.le)).localMat_inv
  rw [branch_loop hp hi, germJet_mul m (a.op_mul c) b, germJet_mul m a c, germJet_const]
  rfl


namespace Dress.Valid

variable {τ : Ticket B R r k b H q u t K ρ X N d L n m Y h} {dr : Dress S M i m}
  (hd : dr.Valid τ P)
  (hp : P.Mild q m d R L g) (hi : i < q)
include hd hp hi

theorem anchor_eval (p : B.Loop) :
    dr.left.fixup * germJet m B.a (dr.branch P p) * dr.right.fixup =
      1 ⊗ₖ P.letter i p p := by
  have l : AnalyticAt ℂ (ev dr.left.Q) B.a := analyticAt_op_poly ..
  have r : AnalyticAt ℂ (ev dr.right.Q) B.a := analyticAt_op_poly ..
  have c : AnalyticAt ℂ (P.branch i p) B.a := hp.branch_self hi p
  unfold branch
  rw [germJet_mul m (l.op_mul c) r, germJet_mul m l c, ← Guard.jet, ← Guard.jet,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd.to_dual,
    Matrix.mul_assoc _ (dr.right.jet _), hd.to_chart, τ.jet_branch_loop hp.toValid hi,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, τ.dual_chart (full_valid hp.toValid hi),
    Matrix.one_mul, Matrix.mul_assoc, τ.dual_chart (full_valid hp.toValid hi.le), Matrix.mul_one]


theorem continued :
    Paid (5*m - 90*k*m) (t.here.sandwichAt m i B.a (dr.station P) -
      germJet m B.a (dr.branch P (u i))) := by
  obtain ⟨v,hv,hz⟩ := τ.routes i hi
  have h0 : (v 0).center = 0 := by rw [hv.start]; rfl
  have ed : v t.here.depth = .point (u i) := hv.finish
  have ha : ∀ j ≤ t.here.depth, ‖(v j).center - (v t.here.depth).center‖ ≤ exp k := by
    rw [ed]
    exact fun j hj => τ.walk_near (hv.ready j hj)
  have h := trail_sandwich t.here m i (hd.trail hp hi hv) τ.k1 (τ.lengths m) hz h0 ha
  rw [ed, hv.start, beacon, dr.cusp_series hp.toValid hi] at h
  exact h

theorem action_paid :
    Paid (-40*(k*m)) (dr.action P t.here - (1 ⊗ₖ P.letter i (u i) (u i))) := by
  rw [action, ← hd.anchor_eval hp hi, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (((τ.guard_paid hd.left).mul (hd.continued hp hi)).mul
    (τ.guard_paid hd.right)).mono (by linarith only [τ.km, τ.m1])

end Dress.Valid


lemma ideal_steps (P : Payload B S M) (m q : ℕ) (u : ℕ → B.Loop) :
    P.ideal m q u = layout (msteps (V := fun j => Fin m × S j × M j)
      (fun i => 1 ⊗ₖ P.letter i (u i) (u i)) q) := by
  unfold Payload.ideal
  congr 1
  induction q with
  | zero => rw [Payload.word, msteps, msteps, one_kronecker_one]
  | succ q ih => rw [word_succ, msteps, ← ih, ← mul_kronecker_mul, Matrix.one_mul]

namespace Ticket

variable [CarrierClaim] [KernelClaim]
variable (τ : Ticket B R r k b H q u t K ρ X N d L n m Y h)
variable {D : ℝ} (cap : Cap S M q D) (hp : P.Mild q m d R L g)
include τ cap hp

theorem good_step (i) (hi : i < q) :
    Pert (spill t r h D) (-40*(k*m)) (flatStep P t.here m i)
      (1 ⊗ₖ P.letter i (u i) (u i)) := by
  obtain ⟨dr,hd⟩ := τ.dress hp hi
  exact ⟨_, hd.compare cap hi (algebraMap qbar ℂ), hd.action_paid hp hi⟩

theorem good :
    Near (ρ * m * D) (-(R*m)) (P.flatGate t.here m q) (P.ideal m q u) := by
  rw [τ.flatGate hp.toValid, ideal_steps]
  have ex : -40*(k*m) ≤ 5*m := by linarith only [τ.km, τ.m1]
  refine ((Pert.steps (X := fun j => Fin m × S j × M j) ex (τ.good_step cap hp)
    (fun i hi => (Paid.one.kron (τ.ideal_step hp hi)).mono
      (by linarith only [τ.growth]))).layout.mono (τ.rank cap.nonneg) ?_).near

  have hm := Nat.cast_nonneg (α := ℝ) m
  linarith only [mul_le_mul (show 5*m + 2*fee ℂ ≤ 7*m by
      linarith only [τ.m1, fee_le (K := ℂ)]) τ.qk (Nat.cast_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right (τ.Rr.trans τ.rk) hm, τ.km, hm]

theorem guarantees {A : Alphabet B} (ha : AlphabetReady A q r X N) :
    Guarantees q u t d R H K ρ N L A P g m D where
  good := τ.good cap hp
  ideal := τ.ideal hp
  terminal σ := τ.terminal cap hp σ ha
  physical := τ.physical hp
  ordinary hg := τ.ordinary (hg ▸ hp)
  ordinary_small hg := τ.ordinary_small (hg ▸ hp)
  bridge hg _ hp' link := τ.bridge (hg ▸ hp) hp' cap link

end Ticket

theorem Design.runs [CarrierClaim] [KernelClaim] [ModerateClaim]
    (s : Design B R r k b H q u t) : Runs R H q u t where
  toSpecial := s.final_special
  guarantees d {K ρ} hK pρ hρ := by
    have p : Request B R r k b H q u t K ρ (H*K/ρ) (reach H K ρ) := ⟨s,hK,pρ,hρ,rfl,rfl⟩
    obtain ⟨A,ha⟩ := p.alphabet
    obtain ⟨L,hL,tic⟩ := p.tickets d
    refine ⟨L,A,hL,ha.count,ha.quick,?_⟩
    intro S M _ _ _ _ P g m D hm cap hp
    obtain ⟨_,_,_,τ⟩ := tic m hm
    exact τ.guarantees cap hp ha

end OAI.NumberTheory.Transcendence.MumfordTate.L.Jet


namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Curves.Kernel

theorem JetTheorem.assemblyStep [CarrierClaim] [KernelClaim] [ModerateClaim] :
    JetTheorem where
  program geom q u hq hu := by
    obtain ⟨_,_,_,_,s⟩ := Jet.exists_design geom hq hu
    exact ⟨_, s.runs⟩

end OAI.NumberTheory.Transcendence.MumfordTate.L
