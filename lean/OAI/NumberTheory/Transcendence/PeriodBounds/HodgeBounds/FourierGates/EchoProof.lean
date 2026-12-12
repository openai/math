module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Recovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayRecoveryProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PhaseChoice
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FullArrayProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.InnovationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranchOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.RecoveryProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ScheduleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealizationProof

/-!
# Recovering echoes

The freed phase is selected by a simple probabilistic argument,
using `Breeze`. Then by deterministic estimates (`Recovery`,
`Iris`, `Halo`, `Cascade`) the innovation distance test at that
phase approximates a center distance. Supplies `Echo` and hence
the recovery ingredient of `ArrayRecovery`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open scoped OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation Batch Window ShiftedLattice CAT Filter MeasureTheory
open VolumeComparison PriceSelection Supply SurfaceEnergy.JetCost
variable [InterpolationSystem] {K Pkt : Type} [Field K] {c : HodgeEstimate K}

namespace HodgeEstimate

variable (c) (F : Pod ℕ)

abbrev S := c.a.S true
abbrev μ := uMac c.k c.n
abbrev X := F.safe c.j.X
abbrev plus := c.X F ◇ F.safe c.Z
abbrev unit := c.a.Tile F ◇ c.plus F
abbrev page := c.w.Belt F ◇ c.unit F

variable {F} {p : Pitch F}
variable (s : p.Stock)
local notation "T" => table F.C p.l
local notation "fr" => AuxiliaryCompletion F.C p.m

/-- Extend to compiler registers. -/
def sleeve (x : fr (c.X F)) : s.P (c.plus F) :=
  (T).adjoin ((T).base s.I x) (AuxiliaryCompletion.o _ _ _)

/-- Also extend by the branch register. -/
def bell (x : fr (c.X F)) : s.P (c.unit F) :=
  s.copies _ (c.sleeve s x)

lemma iso_sleeve : Isometry (c.sleeve s) :=
  ((T).adjoin_iso _).comp (T).base_iso

lemma sleeve_put (x : F.H c.j.X) :
    c.sleeve s (AuxiliaryCompletion.put _ x) =
      s.solo (x ⊠ hallO _ _) := by
  rw [sleeve, Pitch.Stock.solo, Whole.solo, AuxiliaryCompletion.put_pack, AuxiliaryCompletion.put_hallO, Stock.adjoin_base]

lemma iso_bell : Isometry (c.bell s) :=
  (s.iso_copies _).comp (c.iso_sleeve s)

lemma w_bell [Mask.Full p.m] : WMap (c.bell s) :=
  ((T).w_gate _).comp (((T).w_adjoin _).comp (((T).w_adjoin _).comp (T).w_base))

lemma strip_bell {x y : fr (c.X F)} {a : ℝ} (h : Strip x y a) :
    Strip (c.bell s x) (c.bell s y) a :=
  ((T).bills_gate _).strip_iff.mpr (((T).bills_adjoin _).strip_iff.mpr
    (((T).bills_adjoin _).strip_iff.mpr ((T).bills_base.strip_iff.mpr h)))

variable {c}
variable {L C ε b H θ d : ℝ}
variable {f : ℂ → AuxiliaryCompletion F.C p.m (c.X F)}

section
variable [Mask.Full p.m]
variable {σ : K →+* ℂ} (disc : c.j.Disc F σ p.m c.k c.n C L ε d f)
include disc

lemma input : ∃ z, DiskInput c.S L c.R (c.bell s ∘ f) z :=
  let ⟨_,h⟩ := disc.strip
  ⟨_,(disc.holo.mono Metric.ball_subset_closedBall).map (c.w_bell s),
    fun _ hz => c.strip_bell s (h _ (Metric.ball_subset_closedBall hz))⟩

lemma small (ze : 0 < ε) :
    √(∫ z, (dist (sliceAt (c.bell s ∘ f) (C*c.k) z) ((c.bell s ∘ f) 0) / c.μ)^2
      ∂OAI.Analysis.Harmonic.circleMeasure) ≤ ε := by
  refine Real.sqrt_le_iff.mpr ⟨ze.le,?_⟩
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const (ε^2)) (.of_forall fun z => ?_)).trans_eq (by simp)
  refine pow_le_pow_left₀ (div_nonneg dist_nonneg c.mac_pos.le)
    ((div_le_iff₀ c.mac_pos).mpr ?_) _
  refine ((c.iso_bell s).dist_eq ..).trans_le (disc.local_small _ ?_)
  rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_of_nonneg (Real.exp_nonneg _),neg_mul]

end

/-- K4 conclusions needed with a choice of initial angle. -/
structure Scales (ε : ℝ) (f : ℂ → fr (c.X F)) : Prop where
  cheap : Cheap F.W.toPace c.w.all
  rim : Continuous (sliceAt f c.S)
  capture (z : Circle) : ∃ y, c.w.Captures (c.bell s ∘ f) c.S (fun _ => z) y ∧
    c.w.error y (c.bell s (f 0)) ≤ 2 * (ε * c.μ)

variable {σ : K →+* ℂ}

lemma scales [Mask.Full p.m] (axes : HasAxes p.l.Radius) (ze : 0 < ε)
    (disc : c.j.Disc F σ p.m c.k c.n C L ε d f)
    (h : Recovers L C ε b c.k H θ) {β : ℝ} (hb : β ≤ b)
    (eq : c.S = c.k ^ β) (ht : 0 < θ)
    (fit : c.w.Fits c.k c.S c.R H θ F.b.U F.b.t) :
    Scales s ε f := by
  obtain ⟨_,disk⟩ := input s disc
  obtain ⟨hc,ct,-,k⟩ :=
    (h _ _ _ _ _ le_rfl ht le_rfl hb eq c.pos).2.2 axes s _ _ _ disk _ fit
  refine ⟨hc,(c.iso_bell s).isEmbedding.continuous_iff.mpr ct, fun z => ?_⟩
  obtain ⟨⟨y,a⟩,q⟩ := k fun _ => z
  refine ⟨_,a,?_⟩
  have m : 0 < c.R / √2 := c.mac_pos
  specialize q y a
  rw [rms_div _ m.le] at q
  rw [← mul_assoc, ← div_le_iff₀ c.mac_pos, two_mul]
  exact q.trans (add_le_add (small s disc ze) le_rfl)

variable {s}

abbrev ang (c : HodgeEstimate K) (F : Pod ℕ) (σ : K →+* ℂ) (θ) :=
  c.a.angLim c.w F.b.U (c.a.omega σ) θ

lemma shell {y} (θ) (h : c.w.Captures (c.bell s ∘ f) c.S (fun _ => θ true) y) :
    c.a.Shell c.w
      (fun l j => c.sleeve s (sliceAt f c.S (c.ang F σ θ l j true))) y := by
  refine ⟨_,?_,h⟩

  intro l
  have lim := (tendsto_const_nhds (x := θ true)).mul
    (F.b.U.map (fun i => sample (l i))).le_nhds_lim
  simp only [ang, PrescribedBranch.angLim_true, pick]
  rw [tendsto_nhds_unique (F.b.U.map _).le_nhds_lim lim]
  exact ArrayOf.copies _ _

abbrev dev (c : HodgeEstimate K)
    (σ : K →+* ℂ) (f : ℂ → fr (c.X F)) (θ : Spin) :=
  dist (AuxiliaryCompletion.put p.m (c.j.faceA F σ (fun _ => θ))) (sliceAt f c.S (θ true))

/-- Bundle ear-formation hypotheses to avoid fragments. -/
structure Startled (σ : K →+* ℂ) (f : ℂ → fr (c.X F)) (ε : ℝ) (θ : Spin) : Prop where
  ze : 0 < ε
  check : F.Check
  view : c.j.View c.k c.n c.N F σ
  cost : c.ε * c.R ≤ ε * c.μ
  cascade : ∃ a,
    Cascade (Mean F.b.U c.a.array) (Mean F.b.U c.w.all)
      (fun l j => 2 * ((ε * c.μ)^2 + (c.dev σ f (c.ang F σ θ l j))^2)) a ∧
    a ≤ (3 * (ε * c.μ))^2

variable (s)
variable {τ : Spin}

abbrev sound (c : HodgeEstimate K) (F : Pod ℕ) (σ : K →+* ℂ) :=
  c.r.curve c.a F σ

lemma Startled.wave (h : Startled σ f ε τ) (θ : Spin) :
    dist (s.solo (c.sound F σ θ)) (c.sleeve s (sliceAt f c.S (θ true))) ≤
        ε * c.μ + c.dev σ f θ := by
  rw [dev, ← (c.iso_sleeve s).dist_eq, sleeve_put]
  refine (dist_triangle ..).trans (add_le_add ?_ le_rfl)
  rw [Pitch.Stock.solo, Pitch.Stock.solo, (Whole.iso_solo _ _).dist_eq]
  exact (c.liftWitness.cost F σ _ h.check h.view).1.trans h.cost

abbrev score (c : HodgeEstimate K) (F : Pod ℕ) (σ : K →+* ℂ) (τ : Spin) :=
  fun l j => c.sound F σ (c.ang F σ τ l j)

variable {s}

lemma midpoint (h : Startled σ f ε τ) (sc : Scales s ε f)
    {y : s.P (c.page F)}
    (hy : c.a.Shell c.w (fun l j => s.solo (c.score F σ τ l j)) y) :
    dist (c.w.I c.w.mid y) (s.copies _ (c.bell s (f 0))) ≤ 10 * (ε * c.μ) := by
  have r := mul_pos h.ze c.mac_pos
  obtain ⟨z,cap,k⟩ := sc.capture (τ true)
  obtain ⟨_,avg,bd⟩ := h.cascade
  have yz : dist y z ≤ 3 * (ε * c.μ) := le_of_sq_le_sq
    ((Cascade.sq_le
      (packed s (c.a.Tile F) _ (cheap_array _ _))
      (packed s (c.w.Belt F) _ sc.cheap)
      hy (shell (σ := σ) τ cap) avg (fun l j =>
        (pow_le_pow_left₀ dist_nonneg (h.wave s _) 2).trans add_sq_le)).trans bd)
    (by positivity)
  have err : c.w.error y (c.bell s (f 0)) ≤ 5 * (ε * c.μ) :=
    (c.w.error_array _ _ _).trans ((add_le_add yz k).trans_eq (by ring))
  obtain ⟨_,_,outer⟩ := hy
  have laws := windowInequalities.laws s c.w (c.unit F)
  have q := (laws.estimates 1).mid_rms (laws.array sc.cheap outer)
    (s.copies _ (c.bell s (f 0)))
  simp only [one_mul] at q
  refine q.trans ?_
  exact (mul_le_mul (show √2 ≤ 2 by norm_num) err (Real.sqrt_nonneg _) zero_le_two).trans_eq
    (by ring)

section
variable (e : c.PacketGrid)
variable {p : Pitch e.F} {s : p.Stock}
variable {f : ℂ → AuxiliaryCompletion e.F.C p.m (c.X e.F)}

lemma accuracy [Mask.Full p.m] (disc : c.j.Disc e.F e.σ p.m c.k c.n C L ε d f)
    (h : Startled e.σ f ε e.θ) (sc : Scales s ε f) :
    |gauge e - d| ≤ 40 * ε := by
  let := zoom
  obtain ⟨y,parse⟩ := halo.parser s e.optic (c.score e.F e.σ e.θ) sc.cheap
    (cheap_array _ _) e.report.samples
  refine (abs_sub_le ..).trans ((add_le_add (show _ ≤ 11 * ε from ?_) disc.center).trans
    (by linarith only [h.ze]))
  rw [gauge, ← sub_div, abs_div, abs_of_pos c.mac_pos, div_le_iff₀ c.mac_pos,
    ← ((s.iso_copies (c.w.Rack _)).comp (c.iso_bell s)).dist_eq,
    parse.gauge, mul_assoc]
  rw [show (11:ℝ) = 10+1 by norm_num, add_mul, one_mul, ← Real.dist_eq]
  refine (dist_dist_dist_le ..).trans (add_le_add (midpoint h sc parse.shell) ?_)
  rw [Function.comp_apply, (s.iso_copies _).dist_eq, bell, (s.iso_copies _).dist_eq,
    sleeve_put, Pitch.Stock.solo, Pitch.Stock.solo, (Whole.iso_solo _ _).dist_eq]
  exact (c.liftWitness.cost _ _ _ h.check h.view).2.trans h.cost

end

variable [NumberField K] [Mask.Full p.m]

lemma phased {D : PD K Pkt} {t : Ticket D Spin} {v : Draw D}
    (disc : c.j.Disc F v.σ p.m c.k c.n C L ε d f)
    (ze : 0 < ε) (sc : Scales s ε f) (ec : c.ε = ε/2)
    (m : Matches F v) (clear : t.Cleared (hue Bool) v (1/2))
    (view : c.j.View c.k c.n c.N F v.σ) :
    ∃ e : c.PacketGrid, Admitted t e ∧ |gauge e - d| ≤ 40 * ε := by
  have cont : Continuous (c.dev v.σ f) :=
    ((AuxiliaryCompletion.isometry_put _).continuous.comp disc.continuous).dist
      (sc.rim.comp (continuous_apply _))
  rw [Ticket.Cleared, ← m.ultra] at clear
  obtain ⟨_,_,_,stamp,lim,q⟩ := breeze c.a c.w (c.a.omega v.σ) (mul_pos ze c.mac_pos)
    cont disc.error clear
  rw [m.ultra] at stamp
  refine ⟨⟨F,m.toCheck,_,view,_,_,lim⟩,⟨v,m,rfl,stamp⟩, accuracy _ disc
    ⟨ze,m.toCheck,view,?_,_,q⟩ sc⟩
  rw [ec, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left c.half_le ze.le

end HodgeEstimate

open HodgeEstimate

omit [InterpolationSystem] in
public theorem Echo.of_prerequisites (r : Recovery) : Echo where
  hear C L b ε cp lh hb ze := by
    obtain ⟨H,θ,hh,ht,h⟩ := r.estimate L C ε (by linarith) cp ze
    refine ⟨H,θ,hh,ht,?_⟩
    filter_upwards [h b hb] with k recov K Pkt _ _ D t c β ck eq ble fits ec d near
    subst k
    obtain ⟨F,v,m,clear,view,mask,full,_,disc⟩ := near
    rw [← m.ultra, ← m.t] at fits
    let p : Pitch F := ⟨mask,Nook.full _ _⟩
    let s : p.Stock := ⟨fun _ => ULift ℕ, fun _ => inferInstance⟩
    have : Mask.Full p.m := full
    have : p.l.Broad := ⟨fun g => Mask.Full.poly (S := mask) g.allowed⟩
    exact phased disc ze (scales s (Nook.Broad.axes _) ze disc recov ble eq ht fits)
      ec m clear view

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
