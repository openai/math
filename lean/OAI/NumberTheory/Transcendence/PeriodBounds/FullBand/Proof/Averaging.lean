module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandAverages
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Nesting
import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Proof.Robust
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ChordMeans
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.CenterMeans
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Barycenters

/-!
# Averaging on full bands

Proof of the chime laws for *Arithmetic estimates* §E8.
Credits as in `FullBand.CalibrationTest`.
Includes adaptations (modified) from `StateSpace.Step.Core.Length`
(estimating chord / center distances to embedded finite averages).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.CalibrationTest

open LimitStates Filter Set
open scoped Alphabet

universe v

section Generic
variable [Digit] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]
variable {S : α → Type v} {c : CalibrationTest B t I S}

lemma proxy [StateLaws] [B.VanishingBatch] {i} (a : c.At i) {x : S i → StateSpace (B.arena i) t I} (h : c.Nice x) :
    (c.ring x).Proxy (fun n => c.listen x (radial n)) := by
  obtain ⟨h, b, R, hx⟩ := h
  refine ⟨(a.close h hx).localized, fun n => a.caps (a.regular_restriction h _)
    (fun s => StateSpace.caps_restrict _ _), ?_⟩
  refine Verify.patch (b.decay_fee.const_mul 2) <| (b.ready_eventually R).mono fun n hn => ?_
  rw [Real.norm_of_nonneg dist_nonneg]
  exact a.estimate h (a.regular_restriction h _) (fun s => StateSpace.close_dist (hx s) hn le_rfl)

/-- We also test samples with access to the finer index. -/
abbrev Deep (S : α → Type v) := ∀ p : α × ℕ, S p.1

lemma more (s : Deep S) {P : ∀ i, S i → Prop}
    (h : ∀ d : ∀ i, S i, ∀ᶠ i in B.U, P i (d i)) :
    ∀ᶠ p in B.deep.U, P p.1 (s p) := by
  -- routine selection (cf. AverageRule.select)
  have ne (i) : Nonempty (S i) := ⟨s (i,0)⟩
  refine (Inner.eventually_both _ default).mpr ?_
  exact (h fun i => Classical.epsilon (fun j => ¬P i j)).mono fun i hi =>
    Eventually.of_forall fun n => Classical.byContradiction fun hj =>
      Classical.epsilon_spec (p := fun j => ¬P i j) ⟨_,hj⟩ hi

lemma vanish (f : ∀ i, S i → ℝ) (h : ∀ d : ∀ i, S i, B.eval (fun i => f i (d i)) = 0)
    (s : Deep S) :
    B.deep.eval (fun p => f p.1 (s p)) = 0 := by
  refine (Scale.eval_eq_zero_iff _).mpr fun _ ha =>
    more (B := B) s (P := fun i j => B.weight i * f i j ∈ _) ?_
  exact fun d => (Scale.eval_eq_zero_iff _).mp (h d) ha

def peek (x : Family B t I S) (s : Deep S) : BandFamily B.deep t I :=
  fun p => x p.1 (s p)

def Ok (x : Family B t I S) := ∀ d, (sample x d).Live

variable {x y : Family B t I S}

lemma peek_vanish (h : ∀ d, (sample x d).D (sample y d) = 0) (s : Deep S) :
    (peek x s).D (peek y s) = 0 :=
  vanish (B := B) (fun i j => ((x i j).Ds 0 (y i j)).toReal) h s

lemma Ok.live (hx : Ok x) (s : Deep S) : (peek x s).Live := by
  classical
  exact {
    localized := more (B := B) s (P := fun i j => (x i j).Localized) (fun d => (hx d).localized)
    self := peek_vanish (fun d => (hx d).self) _
    sign := peek_vanish (x := fun i j => (x i j).act (-1)) (fun d => (hx d).sign) _
  }

variable [B.VanishingBatch]

local instance deep_fervent : B.deep.VanishingBatch := by unfold Batch.deep Batch.deepIn; infer_instance

section
variable [Core]

def node (x : Family B t I S) (J : α × ℕ → DigitBand I) (s : Deep S) :=
  (peek x s).obj.restrict J

lemma node_le (hx : Ok x) (hy : Ok y) (h : ∀ d, (sample x d).obj ≤ (sample y d).obj)
    (J) (s : Deep S) :
    node x J s ≤ node y J s := by
  refine restrict_mono _ (le_iff.mpr ?_)
  rw [← (hx.live s).shows.D (hy.live s).shows]
  exact peek_vanish (fun d => ((hx d).shows.D (hy d).shows).trans (le_iff.mp (h d))) _

abbrev bound (S : α → Type v) (a : FullBand B t I) : Family B t I S :=
  fun i _ => a.rep i

abbrev wide (p : α × ℕ) : DigitBand I := radial p.2

lemma ok_bound (a : FullBand B t I) : Ok (bound S a) := fun _ => a.shows.live

lemma node_wide (a : FullBand B t I) (s : Deep S) :
    node (bound S a) wide s = a.full :=
  (((ok_bound a).live s).shows.restrict wide).eq.symm.trans a.obj_rep_full

lemma node_mem (hx : Ok x) {a b}
    (h : ∀ d, (sample x d).obj ∈ Icc a b) (s : Deep S) :
    node x wide s ∈ Icc a.full b.full := by
  rw [← node_wide a s, ← node_wide b s]
  exact ⟨node_le (ok_bound a) hx (fun d => a.shows.eq.trans_le (h d).1) _ _,
    node_le hx (ok_bound b) (fun d => (h d).2.trans_eq b.shows.eq.symm) _ _⟩

end

abbrev Sound (B : Batch α) (S : α → Type v) :=
  AverageRule B.deep (fun p => S p.1)

structure Agrees (c : CalibrationTest B t I S) (G : Sound B S) : Prop where
  at_i (i) : c.At i
  reg {p : α × ℕ} {J : DigitBand I} {y : S p.1 → B.arena p.1 (Labels J)} :
    c.regular y → G.reg (i := p) y
  hear {p : α × ℕ} {J : DigitBand I} (y : S p.1 → B.arena p.1 (Labels J)) :
    G.apply (i := p) y = c.hear y

def input (x : Family B t I S) (J : α × ℕ → DigitBand I) :
    AverageRule.Family B.deep (fun p => S p.1) (fun p => Labels (J p)) :=
  fun p s => (x p.1 s).restrict (J p)

namespace Agrees

variable {G : Sound B S} (a : Agrees c G)
include a

omit [B.VanishingBatch] in
lemma center_wide (x : Family B t I S) :
    G.center (input x wide) = c.listenFull x default :=
  funext fun p => a.hear (input x wide p)

omit [B.VanishingBatch] in
lemma center_on (x : Family B t I S) (J : α → DigitBand I) :
    G.center (input x (fun p => J p.1)) = (c.listenOn x J).deeper default :=
  funext fun p => a.hear (input x _ p)

variable [StateLaws]

lemma proxy_full (hx : c.Good x) (u) :
    (c.center x).Proxy (c.listenFull x u) :=
  hx.nice.mono fun _ hi => proxy (a.at_i _) hi

variable [Nesting]

lemma good (hx : c.Good x) (J) : G.Good (input x J) (node x J) where
  reg := (Inner.eventually_both _ default).mpr <|
    hx.nice.mono fun _ hi => Eventually.of_forall fun _ =>
      a.reg ((a.at_i _).regular_restriction hi.smooth _)
  bounded := ⟨_, _, Eventually.of_forall fun _ _ => StateSpace.caps_restrict ..⟩
  shows s := (Ok.live hx.live s).shows.restrict J

variable [Robust]

lemma live (hx : c.Good x) : (c.center x).Live := by
  have l := (a.good hx wide).live
  rw [a.center_wide] at l
  exact (a.proxy_full hx default).live.mp l

lemma full (hx : c.Good x) (u) :
    (c.listenFull x u).Shows ((c.center x).obj.fullIn u) :=
  (a.proxy_full hx u).shows_iff.mpr ((a.live hx).shows.fullIn _)

lemma mean (hx : c.Good x) :
    G.ArithmeticOrbits (node x wide) (c.center x).obj.full := by
  refine ⟨_, a.good hx wide, ?_⟩
  rw [a.center_wide, ← fullIn_default]
  exact a.full hx default

lemma small (hx : c.Good x) {l r} (h : ∀ d, (sample x d).obj ∈ Icc l r) {J}
    (hr : l.Retains r J) :
    (c.listenOn x J).Shows ((c.center x).obj.restrict J) := by
  let K : α × ℕ → DigitBand I := fun p => J p.1
  have p : K ≤ᶠ[B.deep.U] wide := B.deepIn_radial default J
  have v := (IntoLens.reflects default).mpr hr
  rw [fullIn_default, fullIn_default] at v
  have m := (Tuned.window p).mean v (a.mean hx) (node_mem hx.live h)
  have e : Obj.window K ∘ node x wide = node x K :=
    funext fun _ => window_restrict _ p
  rw [e] at m
  apply (Raw.shows_deeper_iff default).mp
  rw [← a.center_on, ← window_fullIn, fullIn_default]
  exact m.shows (a.good hx K)

lemma works : c.Works where
  at_i := a.at_i
  proxy := proxy (a.at_i _)
  live := a.live
  mono hx hy h := full_le_full.mp ((a.mean hx).mono (a.mean hy) (node_le hx.live hy.live h wide))
  interval hx _ _ h := (a.mean hx).mem (node_mem hx.live h)
  listenFull := a.full
  listenOn hx _ _ h _ hr := a.small hx h hr

end Agrees
end Generic

section Pointwise

open OAI.NumberTheory.Transcendence.Schanuel.CAT SurfaceEnergy MeasureTheory

variable [StateLaws] [Arena.Facts]
variable [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I]

lemma geo_at (r) (i) : (geo B t I r).At i where
  regular_restriction _ _ := trivial
  caps h hc := (AverageRule.geo B r).caps_apply h hc
  close _ _ _ hc := StateSpace.geoconvex_close _ _ (hc false) (hc true) (r i)
  estimate {x} _ _ y _ _ hd := by
    dsimp only [geo]
    rw [StateSpace.isometry_val.map_chord, (AmbientSpace.isometry_embed _).map_chord]
    obtain ⟨b, h⟩ := AverageRule.geo_aux (fun b => dist (x b).val (AmbientSpace.embed t (y b))) (r i)
      (dist_chord_le ..)
    exact h.trans (hd b)

lemma disk_at (i) : (disk B t I).At i where
  regular_restriction h J := (StateSpace.lipschitz_restrict J).continuous.comp h
  caps h hc := (AverageRule.disk B).caps_apply h hc
  close {x} h _ _ hc := by
    rw [show (disk B t I).ring x = _ from disk_ring _ _ _ ⟨x,h⟩]
    exact StateSpace.wClosed_close _ _ ⟨x,h⟩ hc
  estimate {x} hx _ y hy _ hd := by
    let p : C(Circle, AmbientSpace (B.arena i) t I) := ⟨_, StateSpace.isometry_val.continuous.comp hx⟩
    let q : C(Circle, AmbientSpace (B.arena i) t I) :=
      ⟨_, (AmbientSpace.isometry_embed _).continuous.comp hy⟩
    rw [show (disk B t I).ring x = _ from disk_ring _ _ _ ⟨x,hx⟩,
        show (disk B t I).hear y = _ from disk_hear _ _ _ ⟨y,hy⟩,
        StateSpace.wMap_val.map _ p (fun _ => rfl), (AmbientSpace.wMap_embed _).map _ q (fun _ => rfl)]
    refine (lipschitz_wCenter.dist_le_mul ..).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact (ContinuousMap.dist_le (dist_nonneg.trans (hd 1))).mpr hd

lemma moment_at {S : α → Type v} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (p i)] (i) :
    (moment B t I p).At i where
  regular_restriction h J := IsL1.map h (StateSpace.lipschitz_restrict J)
  caps h hc := (AverageRule.moment B p).caps_apply h hc
  close h _ _ hc := IsL1.bary_mem h (StateSpace.isClosed_close ..) (StateSpace.geoconvex_close ..)
    (ae_of_all _ hc)
  estimate hx _ _ hy d hd := by
    dsimp only [moment]
    rw [IsL1.isometry_bary hx StateSpace.isometry_val,
      IsL1.isometry_bary hy (AmbientSpace.isometry_embed _)]
    refine ((IsL1.map hx StateSpace.isometry_val.lipschitzWith).dist_bary
      (IsL1.map hy (AmbientSpace.isometry_embed _).lipschitzWith)).trans ?_
    refine le_trans (b := ∫ _s, d ∂(p i)) ?_ (by simp)
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => dist_nonneg)
      (integrable_const _) (ae_of_all _ hd)

end Pointwise

variable [StateLaws] [Robust] [Nesting]

public theorem chord_holds : ChordLaw where
  chordWorks B _ t I _ r :=
    Agrees.works (G := AverageRule.geo B.deep (fun p => r p.1)) ⟨geo_at B t I r, id, fun _ => rfl⟩

public theorem disk_holds : DiskLaw where
  diskWorks B _ t I _ := Agrees.works (G := AverageRule.disk B.deep) ⟨disk_at B t I, id, fun _ => rfl⟩

public theorem barycenter_holds : BaryLaw.{v} where
  momentWorks B _ t I _ _ _ p _ :=
    Agrees.works (G := AverageRule.moment B.deep (fun i => p i.1)) ⟨moment_at B t I p, id, fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.CalibrationTest
