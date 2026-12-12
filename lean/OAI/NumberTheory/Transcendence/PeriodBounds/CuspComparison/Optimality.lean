module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ShiftBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.MomentRounding

/-! # Putting the glow estimates together
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace

variable {α ι : Type} [Fintype ι] {l : Filter α} {k : α → ℝ}
variable {A : α → Arena} {m : ∀ i, Meter (A i)} {t : Therm} {q : Query ι}
variable {v : ∀ i, DepthState (A i) ι (k i)}

section
variable (r : Round (full l) (fun p => k p.1) (fun p => m p.1)
  (fun p => radial p.2) (fun _ (_ : Unit) => ask q))

lemma optimum_iff (x : ∀ (i : α) (n : ℕ), A i (box ι n)) :
    Optimum l k m t q x ↔ r.Wins t (fun p => x p.1 p.2) := by
  have e : r.goal t = t.width ^ 2 := by simp [Round.goal]
  constructor
  · intro h
    refine ⟨⟨h.lower, fun _ => h.pass⟩, ?_⟩
    rw [e]
    exact h.distance
  · intro h
    refine ⟨h.lower, h.pass (), ?_⟩
    rw [← e]
    exact h.sq

variable [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] [AmbientSpace.AmbientFacts]
include r

lemma optimum_raw [HeatFacts]
    (s : ControlledSeed l k m t q v) (h : AsymptoticMeasurements l k m) :
    Optimum l k m t q (fun i n => raw t (v i) n) := by
  obtain ⟨C,hc⟩ := s.bounded
  apply (optimum_iff r _).mpr
  refine Round.Plays.win ⟨.of_forall (fun _ => lower_rawOn (s.heats _) _),fun _ => ?_⟩ ?_
  · apply (h.season.pull outer).quiet
    intro d
    obtain ⟨toll,L⟩ := h.laws
    refine ⟨kindleFee toll t (max 1 ‖q‖) C (d^2), ?_⟩
    rw [eventually_curry_iff]
    filter_upwards [hc] with i hi
    filter_upwards [(dark ι (k i)).eventually_radial] with n hn
    exact (((L i).kindle (le_max_left ..) (le_max_right ..) hi).full _ hn).2.2 (d^2) |>.quiet
  · refine ⟨√C, ?_⟩
    rw [eventually_curry_iff]
    filter_upwards [hc] with i hi
    filter_upwards [(dark ι (k i)).eventually_radial] with n hn
    exact (hi.ticket.grow hn).ordinary

variable [CoreFacts] {a : ∀ i, StateSpace (A i) t ι}

lemma optimum_rho
    (pass : radialPass l k m t (fun i => (a i).rho) (fun _ _ => q))
    (bd : ∃ C, ∀ᶠ i in l, dist (a i).val (AmbientSpace.step (A i) t ι 0) ≤
      t.width * √(Real.log (k i)) + C) :
    Optimum l k m t q (fun i n => (a i).rho n) := by
  obtain ⟨C,b⟩ := bd
  exact (optimum_iff r _).mpr (Round.Plays.win
    ⟨.of_forall (fun _ => (caps_restrict ..).lower), fun _ => pass⟩
    ⟨C, (outer.eventually b).mono (fun _ hi => (dist_step ..).trans hi)⟩)

lemma optimum_near [HeatFacts]
    (ox : Optimum l k m t q (fun i n => (a i).rho n))
    (ov : Optimum l k m t q (fun i n => raw t (v i) n)) :
    Faint l k (fun i => dist (a i).val (AmbientSpace.embed t (v i))) := by
  have near := ((optimum_iff r _).mp ox).near ((optimum_iff r _).mp ov)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have d := Metric.tendsto_nhds.mp near (ε/2) (half_pos hε)
  rw [eventually_curry_iff] at d
  filter_upwards [d] with i di
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ((((tendsto_rho _).dist tendsto_const_nhds).div_const _).dist tendsto_const_nhds)
  filter_upwards [di, (dark ι (k i)).eventually_radial] with n hn bn
  rw [← embed_rawOn (v i) bn, (AmbientSpace.isometry_embed _).dist_eq]
  exact hn.le

variable [DecidableEq ι] [StepMotion] [ActionFacts] [MaxwellConstruction] [WarmFacts] [FeeFacts]

lemma shines {light : Lights ι}
    (s : ControlledSeed l k m t q v) (h : AsymptoticMeasurements l k m) (lens : Lens light q) :
    Shines l k m q v (fun i => bulb t light (v i)) := by
  refine ⟨?_, fun _ => wide s h lens⟩
  have e := wide s h lens (S := {1}) isCompact_singleton (by simp)
  obtain ⟨vis,b⟩ := burn s lens.natural
  have act := e.pass (fun _ _ => 1) (.of_forall fun _ => rfl)
  simp only [act_one, frame_one] at act
  have o := optimum_rho r act (by obtain ⟨C,g⟩ := b; exact ⟨C,g.mono fun _ gi => gi.2⟩)
  have u := optimum_raw r s h
  exact ⟨vis,b,
    fun d => by simpa only [Set.mem_singleton_iff, forall_eq, act_one, frame_one] using e.quiet d,
    o,u,optimum_near r o u⟩

end

variable [∀ i, (A i).FlagInterpolation] [∀ i, (A i).Fold] [Arena.Facts] [DigitBand.CropLaw]

lemma Season.fullRound {κ : Type} [Finite κ] {qs : κ → Query ι} {lead : κ ↪ ι} {D : ℝ}
    (h : Season l k m) (d : 0 ≤ D)
    (blocks : ∀ s n, s ≤ n → Blocks lead s D (B := radial n) (fun j => ask (qs j))) :
    Round (full l) (fun p => k p.1) (fun p => m p.1)
      (fun p => radial p.2) (fun _ (j : κ) => ask (qs j)) := by
  have season := h.pull outer
  refine ⟨season.grows, cost season.laws, lead, D, d, ?_⟩
  rw [eventually_curry_iff]
  exact .of_forall fun i => (eventually_ge_atTop (seat (k i))).mono fun n hn => blocks _ _ hn

lemma Season.singleRound {lead : Unit ↪ ι} {D : ℝ}
    (h : Season l k m) (d : 0 ≤ D)
    (blocks : ∀ s n, s ≤ n → Blocks lead s D (B := radial n) (fun _ => ask q)) :
    Round (full l) (fun p => k p.1) (fun p => m p.1)
      (fun p => radial p.2) (fun _ (_ : Unit) => ask q) :=
  h.fullRound d blocks

lemma Season.realRound (h : Season l k m) :
    Round (full l) (fun p => k p.1) (fun p => m p.1)
      (fun p => radial p.2) (fun _ (_ : Unit) => ask reQ) :=
  h.fullRound (le_refl 0) (fun _ _ hs => coord_blocks (Straddles.radial' hs))

lemma Season.duoRound (h : Season l k m) (τ : ℂ) :
    Round (full l) (fun p => k p.1) (fun p => m p.1)
      (fun p => radial p.2) (fun _ (_ : Unit) => ask (pairQ τ)) :=
  h.fullRound (norm_nonneg τ) (fun _ _ hs => pair_blocks (Straddles.radial' hs) le_rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
