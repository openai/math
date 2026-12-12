module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.VaryingTemplates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.SwitchLowerBound

/-!
# Balanced switches

Compare Conjecture.Template.Repeat.Bridge.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open ExactCosts Arith OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis Filter Topology
open SectorLimits (FiniteEdge)

section

variable {ι : Type} {w : ValuedScale ι}

lemma rad_zero (m : ι → PortLayout) (h : Cap w.U (fun i => (m i).rad / w.step i)) :
    Tendsto (fun i => (m i).rad) w.U (𝓝 0) := by
  obtain ⟨c,h⟩ := h
  exact squeeze_zero' (.of_forall fun _ => PortLayout.rad_nonneg _)
    (h.mono fun i hi => (div_le_iff₀ (w.step_pos i)).mp hi)
    (by simpa using w.step_zero.const_mul c)

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {S : Set RPlace}
variable {v} (D : ι → Roof K S) (hv : v ∈ S) (m : Mount v)
variable {X : Safe w} {x y : Track X}
variable [PresentationLaws]

lemma cold_bids [Hot] {b : ColdModel w} {z}
    (h : b.RealizesProfiles z) (hx : x.NormalizedTrack) (hy : y.NormalizedTrack)
    (fx : b.screen.InFrame x) (fy : b.screen.InFrame y)
    (a : Booth x y) {s : ι → ℝ} {r} (hs : Tendsto s w.U (𝓝 r)) :
    Tendsto (fun i => a.ice (z i) i (b.side i) (s i)) w.U
      (𝓝 (call (b.screen.view x) (b.screen.view y) r)) :=
  b.trim_outer.mp ((fx.call fy r).trans (h.call_lit hx hy a hs)).symm

variable [FiniteEdge]

lemma switchPriceControl [Slate] [OperatorBounds]
    {b : ColdModel w} (h : b.RealizesProfiles (profiles D))
    {k : ℝ} (hk : ∀ᶠ i in w.U, w.t i ≤ k*w.step i)
    (mat : Matched x y) (a : Booth x y) (s : ℝ)
    (sharp : ∀ {X : Safe w} {c}, X.HasRate c → ∀ a : Drop w, b.screen.Sharp (a.wire X))
    (tag : ∀ i, BoundedSwitchPrice (x.tile i) (y.tile i) (a.bin i) (b.side i) s m (D i) hv (w.t_pos i)) :
    VaryingSwitchControl x y a b s m D hv k := by
  have scored := h.call_lit mat.left.normalizedTrack mat.right.normalizedTrack a (r := s) tendsto_const_nhds
  let e i := 9*k*Real.sqrt (w.step i ^ 2 * Real.log (X.dim i))
  let avg i := a.mean b s m (D i) hv i
  have bound : call (b.showCold x) (b.showCold y) s ≤
      trim b.U (fun p => avg p.1 + e p.1) := by
    let cost i := 20*w.t i + 16*max (a.bin i).dst.rad (x.tile i).rad
    have low : Tendsto cost w.U (𝓝 0) := by
      have d := (rad_zero _ a.rad).max (rad_zero (fun i => (x.tile i).gen.portLayout) x.rad)
      simpa using! (w.t_zero.const_mul 20).add (d.const_mul 16)
    rw [← add_zero (trim b.U _), scored]
    rw [← trim_zero (low.comp b.follows), ← trim_add]
    refine trim_mono ((b.follows.eventually hk).mono fun p hi => ?_)
    exact price_lower (a.bin _) (b.side _) s (D p.1) hv m (w.t_pos p.1)
      (tag p.1) (w.step_pos _) hi
  refine ⟨scored,bound,?_⟩
  intro c hc
  have px := Screen.sharp_colors (s := b.screen) sharp hc mat.left
  have py := Screen.sharp_colors (s := b.screen) sharp hc mat.right
  let F := call (b.screen.view x) (b.screen.view y) s
  have hcold := cold_bids h mat.left.normalizedTrack mat.right.normalizedTrack px.frame py.frame a
    (r := s) tendsto_const_nhds
  let M := (trim w.U avg).toReal
  have havg : Tendsto avg w.U (𝓝 M) := by
    apply tendsto_trim_bounded (a := 0) (b := F + 0)
    · rw [map_zero]
      exact trim_nonneg (.of_forall fun i =>
        mean_nonneg _ _ _ _ (D i) hv ((mat.left i).gleam _) (w.t_pos i))
    · refine le_of_le_of_eq ?_ (trim_tendsto_iff.mpr (hcold.add w.t_zero))
      exact trim_mono (.of_forall fun i =>
        mean_upper _ _ _ _ (D i) hv ((mat.left i).gleam _) ((mat.right i).gleam _) (w.t_pos i))
  refine ⟨px,py,F,M,hcold,havg,?_,?_⟩
  · unfold F
    rw [← px.point, ← py.point]; rfl
  · have he : Tendsto e w.U (𝓝 (9*k*Real.sqrt c)) := hc.sqrt.const_mul _
    apply (HeightGroup.strictMono_liftH (H := OAI.Analysis.RealGerm b.U)).le_iff_le.mp
    rw [← b.trim_outer.mpr hcold, ← b.trim_outer.mpr (havg.add he), ← scored]
    exact bound

end

theorem FlagSwitchEstimates.of_prerequisites
    [FiniteEdge] [PresentationLaws] [Slate] (d : ColdWireLaws) :
    FlagSwitchEstimates where
  kiln := d.1
  weighs D _ hv := {
    finite hp hq hc a g s m _ ht := price_tag a g s D hv m ht hp hq hc
    limit h _ k _ _ _ mat a s m :=
      { switchPriceControl (fun _ => D) hv m h.V k mat a s (d.2 _ _ h).sharp
          (fun i => price_tag _ _ _ _ _ _ _ (mat.left i) (mat.right i) (mat.colors_eq i)) with } }
  orient D _ _ _ _ _ hp hq a d s m _ ht emb he :=
    mean_orient a d s m hp.rat hq.rat D ht emb he
  wire := Labelled.wire
  prod := Labelled.prod
  rows := Labelled.rows
  strength := Labelled.gleam

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
