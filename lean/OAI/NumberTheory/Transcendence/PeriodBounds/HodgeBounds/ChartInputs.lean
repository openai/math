module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# ArchChart chart inputs

Backing the `ArchChart.Plays` reading by
checking the horizontal condition in local sections.
Also two reminders regarding adapted frames.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.MumfordTate.H Filter _root_.Topology

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {I : Type} [Fintype I] [DecidableEq I]
    {b : MarkedBlock P I} (E : ArchChart b)

theorem ArchChart.play_horizontal
    (horizontal : ∀ x : P.Y, ∃ σ : ℂ → P.Y,
      σ (P.z x) = x ∧ ContinuousAt σ (P.z x) ∧
      (∀ᶠ w in 𝓝 (P.z x), P.co (σ w) = (P.base x, w)) ∧
      VHS.Horizontal (E.F ∘ σ) (P.z x))
    (g : ℂ → P.Y) (z : ℂ)
    (hc : ContinuousAt g z)
    (hb : ∀ᶠ w in 𝓝 z, P.base (g w) = P.base (g z))
    (ha : AnalyticAt ℂ (P.z ∘ g) z) :
    VHS.Horizontal (E.F ∘ g) z := by
  obtain ⟨σ, e, c, over, h⟩ := horizontal (g z)
  refine (h.comp (φ := P.z ∘ g) ha).congr ?_
  obtain ⟨s, ho, hm, hinj⟩ := P.local_co.isLocallyInjective (g z)
  have hs : ∀ᶠ y in 𝓝 (g z), y ∈ s := ho.mem_nhds hm
  have cs : Tendsto σ (𝓝 (P.z (g z))) (𝓝 (g z)) := by
    simpa [e] using c.tendsto
  filter_upwards [hc.tendsto.eventually hs,
    ha.continuousAt.tendsto.eventually ((cs.eventually hs).and over), hb]
    with w hw ov ew
  exact congrArg E.F (hinj ov.1 hw (ov.2.trans (Prod.ext ew.symm rfl)))

open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods

variable {B : Pairing I} {F : Filtration I} {q : I → ℤ} {g : Mat I}

-- Fits: use Flare's general result for such filtrations.
lemma fits_frame_iff (s : PolarizedFlagFrame B F q g) (N : ℕ) :
    FlagInterpolation.Fits N F ↔ FlagInterpolation.InScale N q :=
  FlagInterpolation.Shows.fits_iff (A := g) ⟨s.isUnit,s.push⟩

-- Compare Pitch and PLift.Frames.
lemma tone_frame_iff (s : PolarizedFlagFrame B F q g) (a : Antipodal B 0 F) (hot : Bool)
    (x : I → ℂ) (hr : star x = x) :
    Tone hot F x ↔ ∀ i, q i ≠ 0 → frameCoords hot g x i = 0 := by
  refine ⟨(fun h => Tone.frameCoords_zero h hr s a), fun h => ?_⟩
  cases hot
  · rw [← s.push]
    exact (mem_push_iff s.isUnit).mpr (fun i hi => h i hi.ne)
  · intro y hy
    obtain ⟨z,rfl⟩ := mat_surj s.isUnit y
    rw [dotProduct_mulVec]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : q i = 0
    · exact mul_eq_zero_of_right _ (s.mem.mp hy i (by omega))
    · exact mul_eq_zero_of_left (h i hi) _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
