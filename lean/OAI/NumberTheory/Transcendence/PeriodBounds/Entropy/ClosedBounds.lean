module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.TemperatureTests
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Circuits

/-!
# Closedness properties of temperature bounds (§D4)

Closures adapt D.Control (see also OAI.NumberTheory.Transcendence.Schanuel.D.Control);
anchor harmonic adapts SurfaceEnergy.Well.Bright.wMap_line
(avoid large import just for that lemma).
Credits/notices from those files also apply here.

-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped Alphabet unitInterval NNReal

open Equiv SurfaceEnergy

section
variable [Digit] {A : Arena} {X : Type}

private theorem anchor_chord (A : Arena) (X : Type) [Alphabet X] (s u : ℝ) (t : I) :
    A.anchor X ((1 - (t:ℝ))*s + t*u) = chord (A.anchor X s) (A.anchor X u) t := by
  rw [← real_chord]
  apply eq_chord <;> simp [dist_anchor, mul_assoc]

private theorem anchor_w (A : Arena) (X : Type) [Alphabet X] : WMap (A.anchor X) where
  continuous := A.continuous_anchor X
  map u v h := by
    rw [A.shift_wCenter (u := .const _ (A.anchor X 0)) u.continuous
      (fun z => by simp [← h])]
    simp [real_wCenter]

private theorem fill_free {Y : Type} (g : Perm (X × Y))
    (u : C(Circle, A X)) (v : C(Circle, A Y)) {z : ℂ} (hz : z ∈ Metric.closedBall 0 1)
    (h : ∀ p, run g (u p ⊠ v p) = u p ⊠ v p) :
    run g (fill u z ⊠ fill v z) = fill u z ⊠ fill v z := by
  obtain ⟨w, hw, hf⟩ := ReplicaWires.fill_pair u v
  rw [hf z hz]
  exact (PreservesInterpolation.wMap_run (R := Type) (A := X × Y) (B := X × Y) g).fill_map w w
    (fun p => by rw [← hw p, h]) hz

theorem stableLower : StableCap (A := A) (X := X) Lower where
  closed := by
    unfold Lower
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun Y => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun f => ?_
    have c : Continuous (fun p : ℝ × A X => p.2 ⊠ A.anchor Y p.1) := by
      fun_prop
    exact isClosed_eq ((continuous_run _).comp c) c
  convex := by
    intro t k l x y hx hy Y _ _ f
    rw [anchor_chord, ← chord_pack, run_chord, hx f, hy f]
  disk := by
    intro u v h z hz Y _ _ f
    let w : C(Circle, A Y) := ⟨_, (A.continuous_anchor Y).comp u.continuous⟩
    rw [(anchor_w A Y).fill_map u w (fun _ => rfl) hz]
    exact fill_free _ _ _ hz (fun p => h p f)

theorem stableUpper [AddCommGroup X] : StableCap (A := A) (X := X) Upper where
  closed := by
    unfold Upper
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun Y => isClosed_iInter fun _ =>
      isClosed_iInter fun f => ?_
    have c : Continuous (fun p : ℝ × A X => A.anchor Y p.1 ⊠ p.2) := by
      fun_prop
    exact isClosed_eq ((continuous_run _).comp c) c
  convex := by
    intro t k l x y hx hy Y _ f
    rw [anchor_chord, ← chord_pack, run_chord, hx f, hy f]
  disk := by
    intro u v h z hz Y _ f
    let w : C(Circle, A Y) := ⟨_, (A.continuous_anchor Y).comp u.continuous⟩
    rw [(anchor_w A Y).fill_map u w (fun _ => rfl) hz]
    exact fill_free _ _ _ hz (fun p => h p f)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
