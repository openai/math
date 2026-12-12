module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Telescope
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient

/-!
# The pad has localized points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Light

variable [AmbientSpace.AmbientFacts] [HeatFacts] [WarmNext]

lemma warm_bounds [Digit] {ι : Type} [Finite ι]
      (w : ℝ) : ∃ a : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
    t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v →
      (warm t v).Close a (R + 1) ∧
      ∀ {n}, a.Ready (R + 1) n →
        dist (warm t v).val (AmbientSpace.embed t (warmOn t v (radial n))) ≤ a.fee n := by
  obtain ⟨a,h⟩ := WarmNext.warm_next ι w
  refine ⟨a.telescope, fun {A} _ _ {t} hw {R v} hv => ?_⟩
  let f (n) := AmbientSpace.embed t (warmOn t v (radial n))
  have g (n) (hn : a.Ready (R+1) n) : dist (f (n+1)) (f n) ≤ a.fee n := by
    unfold f
    rw [← AmbientSpace.embed_grow (radial_mono (Nat.le_succ n)) (warmOn t v (radial n)),
      AmbientSpace.dist_embed]
    exact h hw hv hn _
  obtain ⟨tend,d⟩ := Bond.tendsto_of_step g
  have c : (limUnder atTop f).Close a.telescope (R+1) :=
    fun _ hn => ⟨_, caps_warmOn hv _, d hn⟩
  unfold Close warm
  rw [(AmbientSpace.holds_of_tendsto (tend.mono_left AmbientSpace.filt_le)).form, val_ofVal c.mem]
  exact ⟨c, @d⟩

end Light

theorem WarmBoundLaw.of_prerequisites [AmbientSpace.AmbientFacts] [HeatFacts] [WarmNext] : WarmBoundLaw where
  warm_bounds := Light.warm_bounds

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
