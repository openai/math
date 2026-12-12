module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.AmbientSpace

/-!
# Using the ambient law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable {ι : Type}

namespace DigitBand

def HoldsZero (B : DigitBand ι) : Prop := B.lo ≤ 0 ∧ 0 ≤ B.hi

lemma HoldsZero.mono {B C : DigitBand ι} (h : B.HoldsZero) (g : B ≤ C) : C.HoldsZero :=
  ⟨fun i => (g i).1.trans (h.1 i), fun i => (h.2 i).trans (g i).2⟩

lemma radial_zero (n : ℕ) : (radial n : DigitBand ι).HoldsZero :=
  ⟨fun _ => neg_nonpos.mpr (Int.natCast_nonneg _), fun _ => Int.natCast_nonneg _⟩

lemma eventually_zero : ∀ᶠ B : DigitBand ι in atTop, B.HoldsZero :=
  (eventually_ge_atTop (radial 0)).mono fun _ => (radial_zero 0).mono

end DigitBand

namespace AmbientSpace

variable [AmbientLaw] [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} [Finite ι]
variable {x : AmbientSpace A t ι}

lemma holds_rho (hx : x.Lives) : Holds (fun n => x.rho n) x := lim_rho hx

lemma tendsto_rho (hx : x.Lives) : Tendsto (fun n => embed t (x.rho n)) atTop (𝓝 x) :=
  (tendsto_restrict hx).comp tendsto_radial

lemma dist_embed {B : DigitBand ι} (t : Therm) (x y : A (Labels B)) :
    dist (embed t x) (embed t y) = dist x y := (isometry_embed _).dist_eq ..

lemma holds_iff (hx : x.Lives) {f : Series A ι} :
    Holds f x ↔ Tendsto (fun n => embed t (f n)) filt (𝓝 x) := by
  have g := (tendsto_rho hx).mono_left filt_le
  constructor
  · intro h
    exact g.congr_dist (by simp only [dist_embed]; exact (holds_rho hx).zero h)
  · intro h
    exact (holds_rho hx).congr_dist (by simpa [dist_embed] using g.dist h)

/-- Restrict a limit in ambient. -/
lemma restrict_lim {α : Type*} {l : Filter α} {f : α → AmbientSpace A t ι}
    (B : DigitBand ι) (hx : x.Lives) (h : Tendsto f l (𝓝 x))
    (hf : ∀ᶠ i in l, (f i).Lives) :
    Tendsto (fun i => (f i).restrict B) l (𝓝 (x.restrict B)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hf, Metric.tendsto_nhds.mp h _ he] with i hi d
  exact (dist_restrict _ hi hx).trans_lt d

lemma continuousOn_restrict (B : DigitBand ι) :
    ContinuousOn (restrict B) (ambient A t ι) := fun _ hx =>
  restrict_lim B hx nhdsWithin_le_nhds self_mem_nhdsWithin

lemma holds_of_tendsto {f : Series A ι} (h : Tendsto (fun n => embed t (f n)) filt (𝓝 x)) :
    Holds f x :=
  have hx := body_ambient.closed.mem_of_tendsto h (.of_forall fun _ => embed_lives _)
  (holds_iff hx).mpr h

/-- If a series of embeds actually converges, its UL holds that point. -/
lemma eq_of_tendsto {f : Series A ι} {y : AmbientSpace A t ι} (g : Holds f y)
    (h : Tendsto (fun n => embed t (f n)) filt (𝓝 x)) : y = x :=
  g.unique (holds_of_tendsto h)
end AmbientSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
