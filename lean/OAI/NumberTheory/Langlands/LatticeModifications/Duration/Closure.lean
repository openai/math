module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.API
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Headliner
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Backstage
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.Tiling
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Festival.RecordingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campus.Close.Closure
import OAI.NumberTheory.Langlands.BF.SingularClosure
import OAI.NumberTheory.Langlands.FBLMSConv
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Duration comparison for a headliner
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open ArithmeticIntersections Arith Filter

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R]
  {T : PlaceTower} {K : LabelKit} {R : RateAtlas K} {f : Festival B T R}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} [(B.prime p).Central]
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {r : Station I l y} {A : Badges} {U : UFrame I}

public theorem bridge_clear (hf : f.Headliner) (hr : r.Valid U A)
    (clear : ∀ n, ∀ᶠ i in U.f, ∀ X, r.Allows A n i X → ∀ j, (r.route ⊤ A i X j).Clear) :
    Bridge f r A U := by
  have := hf.blue
  have := hf.lift
  have := Campus.Close.feedbackKit
  have hd := hf.ready p
  exact bridge_of _ _ _ hr clear (fun _ => FB.convolution _)
    (Festival.recorded_of_valid f hf.screen hf.rate (Set.mem_univ _) hd.calibrated)
    hd (FeedbackKit.feedback _ hd.rigorous)

section
omit [HaveSun] [GenericKit] [VelocityKit]

-- As in Speaker.Amplify, here with Station's badge assignment r.x.
open FieldSetup _root_.Topology

private lemma coarse
    {mm : I → Micro} (hm : BigMicro U mm) (C : ℝ) :
    ∀ᶠ i in U.f, C ≤ (mm i).coarse := by
  growth unfold [Micro.coarse, Micro.bandwidth] [hm.scale]

private lemma clearance
    [HaveTrajectory] (h : r.Valid U A) (b : Badge) (hb : b ∈ A) (n) :
    ∀ᶠ i in U.f, ∀ X, r.Allows A n i X → ∀ j, (r.joints A i X ⟨b,hb⟩ j).Clear := by
  have rp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,hr,hK⟩ := (rp.and
    ((S.okLie.chartAt_ok (r.x b).style).toLocal.compact_cube.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨N,hN⟩ := l.tier_offset n hK
  have tt := h.s.color b hb
  obtain ⟨C,_,c⟩ := l.heights.song_bound (‖r.s0.color b.col‖ + 1) N
  obtain ⟨h₁,h₂⟩ := h.strict b hb
  have hm := h.flight.big b hb
  filter_upwards [h.s.side b hb, tt.eventually (h₁.eventually.and h₂.eventually),
    coarse hm C, ((hm.side_small (r.x b)).mono_right nhdsWithin_le_nhds).eventually
      (ge_mem_nhds hr), tt.norm.eventually (ge_mem_nhds (lt_add_one _))]
    with i hs ord hc side ht
  have ord' : Ordered p (y b.slot) ((r.s i).side b.col) ((r.s i).color b.col) := by
    rw [hs]; exact ord
  intro X hp j row
  let x := (X.pair ⟨_,Finset.mem_image_of_mem _ hb⟩).offset (X.offset b)
  have hx : x.Tier N :=
    hN _ (hp.tier _) _ ((S.chartAt (r.x b).style).cube_mono side (hp.inside _ hb))
  exact ⟨l.kinematics.song_sane _ (subset_closure ord') _ _ _,
    (c x hx ht _ _ _ _).mono hc⟩

end

omit [HaveSun] [GenericKit] [VelocityKit] in
public theorem clear_all [HaveTrajectory] (hr : r.Valid U A) :
    ∀ n, ∀ᶠ i in U.f, ∀ X, r.Allows A n i X → ∀ j, (r.route ⊤ A i X j).Clear := by
  intro n
  filter_upwards [eventually_all.mpr (fun b : A => clearance hr b b.prop n)] with i hi
  exact fun X hp j => hi j.1 X hp j.2

public theorem bridge [HaveTrajectory] (hf : f.Headliner) (hr : r.Valid U A) :
    Bridge f r A U := by
  exact bridge_clear hf hr (clear_all hr)

public theorem tautPlayback [HaveTrajectory] (hf : f.Headliner)
    (g : Encore (B.prime p)) (hr : r.Valid U A) :
    PressureRoots.TautPlayback f r A U.f := by
  intro n k
  have := hf.blue
  have := hf.lift
  have := Campus.Close.feedbackKit
  have fb : (f.fleet p).Feedback := FeedbackKit.feedback _ (hf.ready p).rigorous
  filter_upwards [(bridge hf hr).playback n k,
    loud r A f hr (clear_all hr) fb n] with i hplay hl
  refine fun X hp j => ⟨hplay _ hp j, fun e => ?_⟩
  rw [← g.agrees e]
  exact hl _ hp (g.seat e) j

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
