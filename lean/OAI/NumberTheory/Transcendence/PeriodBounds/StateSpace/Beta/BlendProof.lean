module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Blend
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ClosedCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ShiftCosts

/-!
# The averaging certificate

For *Arithmetic estimates* §D.5, supplying `Stamp.CostAveraging`.

For `av_mem_pi` we closely adapt the packing argument and application
in `OAI.NumberTheory.Transcendence.PeriodBounds.HeightBound.Lens` (`packed`, `Lens.jensen`)
to finite averaging and universes here; compare also `D.BundleSplit`
(`encode`). And we reuse the fee sublevel closed-convexity proof
from `D.Lowering` (`both`). Thanks!
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Set
open scoped OAI.NumberTheory.Transcendence.Schanuel Topology

universe u

namespace SurfaceEnergy

variable {X : Type u} [MetricSpace X] [CompleteSpace X] [Space X] [Nonempty X]
variable {ι J : Type*} [Finite J] [Nonempty J]

private lemma av_pack (f : J → ι → X) (s : Finset ι) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : Space Y) (_ : CompleteSpace Y)
      (g : J → Y), ∀ i ∈ s, ∃ (p : Y → X), Continuous p ∧
        (∀ a b t, p (chord a b t) = chord (p a) (p b) t) ∧
        (∀ j, p (g j) = f j i) ∧
        p (av g) = av (fun j => f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X, inferInstance, inferInstance, inferInstance,
      fun _ => Classical.ofNonempty, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Y, _, _, _, g, cover⟩ := ih
    refine ⟨WithLp 2 (X × Y), inferInstance, inferInstance, inferInstance,
      fun j => WithLp.toLp 2 (f j i, g j), ?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|mem
    · refine ⟨WithLp.fst, WithLp.continuous_fst .., fun a b t => ?_, fun _ => rfl, ?_⟩
      · rw [prod_chord]; rfl
      · rw [prod_av (fun j => f j k) g]; rfl
    · obtain ⟨p, cont, chord, image, eq⟩ := cover k mem
      refine ⟨p ∘ WithLp.snd, cont.comp (WithLp.continuous_snd ..),
        fun a b t => ?_, image, ?_⟩
      · rw [prod_chord]
        exact chord ..
      · rw [prod_av (fun j => f j i) g]
        exact eq

public lemma av_mem_pi [Finite ι] {f : J → ι → X} {s : Set (ι → X)}
    (hc : IsClosed s)
    (hv : ∀ a ∈ s, ∀ b ∈ s, ∀ t, (fun i => chord (a i) (b i) t) ∈ s)
    (hf : ∀ j, f j ∈ s) :
    (fun i => av (fun j => f j i)) ∈ s := by
  let := Fintype.ofFinite ι
  obtain ⟨Y, _, _, _, g, cover⟩ := av_pack f Finset.univ
  choose p cont ch image eq using fun i => cover i (Finset.mem_univ i)
  let place (y : Y) i := p i y
  rw [← funext eq]
  refine av_mem (s := place ⁻¹' s) (hc.preimage (continuous_pi cont)) ?_ ?_
  · intro a ha b hb t
    rw [Set.mem_preimage, show place (chord a b t) =
      (fun i => chord (place a i) (place b i) t) from funext fun i => ch i a b t]
    exact hv _ ha _ hb t
  · intro j
    rw [Set.mem_preimage, show place (g j) = f j from funext fun i => image i j]
    exact hf j

end SurfaceEnergy

namespace Stamp
open FieldRecovery

section
variable {X : Type 1} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [WSpace X] [Space X] [DiskSpace X] [PureSpace X]

-- For fee convex sublevel: see D.Lowering, `both`.
lemma average_gentle [Charge.{1}] {J : Type} [Finite J] [Nonempty J]
    {F : J → X → X} (h : ∀ j, Gentle (F j)) :
    Gentle (fun x => av (fun j => F j x)) where
  lip := .of_dist_le_mul fun x y => by
    -- cf. Reynolds.Orbit
    let := Fintype.ofFinite J
    exact (dist_av ..).trans (Finset.expect_le Finset.univ_nonempty
      fun j _ => (h j).lip.dist_le_mul x y)
  le {_} _ _ _ _ {ι} _ {P} hP x := by
    have p := Charge.for_fee hP X
    let s := {y : ι → X | fee P y ≤ fee P x}
    exact av_mem_pi (s := s) (f := fun j => F j ∘ x)
      (isClosed_le p.continuous continuous_const)
      (fun a ha b hb t => by
        refine (p.convex ..).trans ?_
        change fee P a ≤ fee P x at ha
        change fee P b ≤ fee P x at hb
        have h₁ := sub_nonneg.mpr t.2.2
        have h₂ := t.2.1
        linear_combination (1 - (t : ℝ)) * ha + (t : ℝ) * hb)
      (fun j => (h j).le hP x)

lemma lim_gentle [Charge.{1}] {F : ℕ → X → X} (h : ∀ n, Gentle (F n))
    {T : X → X} (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (T x))) :
    Gentle T where
  lip := (isClosed_setOfPred_lipschitzWith _).mem_of_tendsto (tendsto_pi_nhds.mpr ht)
    (.of_forall fun n => (h n).lip)
  le hP x := le_of_tendsto (((Charge.for_fee hP X).continuous.tendsto (T ∘ x)).comp
    (show Tendsto (fun n => F n ∘ x) _ _ from tendsto_pi_nhds.mpr fun _ => ht _))
    (.of_forall fun n => (h n).le hP x)

variable {Y : Type 1} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]

lemma restrict_gentle [Spring.{1,1}] {F : X → X} (h : Gentle F)
    {i : Y → X} (hw : WMap i) (hi : Isometry i)
    (hr : MapsTo F (range i) (range i)) :
    ∃ G, Gentle G ∧ ∀ y, i (G y) = F (i y) := by
  choose G eq using fun y => hr (mem_range_self y)
  refine ⟨G, ⟨.of_dist_le_mul fun y z => ?_, ?_⟩, eq⟩
  · rw [← hi.dist_eq, eq, eq, ← hi.dist_eq y]
    exact h.lip.dist_le_mul ..
  · intro S _ _ _ _ ι _ P hP x
    rw [← RecenteringSystem.toll hP hw hi (G ∘ x), ← RecenteringSystem.toll hP hw hi x,
      show (fun j => i ((G ∘ x) j)) = F ∘ (i ∘ x) from funext fun _ => eq _]
    exact h.le hP _

end

public theorem CostAveraging.of_prerequisites [Press] [Spring.{1,1}] [Charge.{1}]
    [Bound.{1,1}] : CostAveraging where
  averageCosts := {
    isometry := fun hw hi => ⟨hi.lipschitzWith, fun hP x => (RecenteringSystem.toll hP hw hi x).le⟩
    average := average_gentle
    lim h _ ht := lim_gentle h ht
    restrict h _ _ _ _ _ _ _ _ _ hw hi hr := restrict_gentle h hw hi hr
    -- As in Closed (`SurfaceCostProof.drops`), here for general spaces
    certify {F} h := Press.drop h.lip fun _ _ _ _ _ _ => {
      hole hP f := div_le_div_of_nonneg_right (h.le hP f) (by positivity)
      field hf := ⟨hf.thenLocal h.lip.locallyLipschitz, ENNReal.div_le_div_right
        (Bound.map F h.lip.locallyLipschitz h.le hf) _⟩
    }
  }

end Stamp
end OAI.NumberTheory.Transcendence.PeriodBounds
