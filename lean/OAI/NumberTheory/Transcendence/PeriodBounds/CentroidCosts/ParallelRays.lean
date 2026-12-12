module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.MaskLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.LabelCoordinates
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CircleInterpolation
import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Amplification

/-!
# Mask by parallel rays

Use that the two points have known signed Busemann
coordinate on an actual line, and use submean and saturation.
Compare Schanuel.CAT.Busemann and Schanuel.MatrixAction.Translation. The crucial common
opposite direction comes from phase invariance at a shared tap;
see Flips.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped NNReal

namespace ThetaGates

open MeasureTheory Metric Set

universe u
variable {X Y : Type u} [MetricSpace X] [MetricSpace Y]

lemma Simple.pre {b : Circle → X} {f : X → Y} (hf : Function.Injective f)
    (h : Simple (fun ζ => f (b ζ))) : Simple b := by
  let : Nonempty X := ⟨b 1⟩
  simpa [Function.leftInverse_invFun hf _] using h.post (Function.invFun f)

variable [Space X] [CompleteSpace X]

private lemma match_flow (l : Line X) (t : ℝ≥0) {x y : X}
    (hx : l.neg.bus x ≤ -(t:ℝ) * l.speed^2) (hy : l.pos.bus y ≤ 0)
    (hd : dist x y ≤ t * l.speed) :
    l.pos.flow t x = y := by
  refine (Ray.eq_flow _ hd ?_).symm
  change _ ≤ _ - _ * l.speed ^ 2
  linarith [l.bus_add_nonneg x]

variable [WSpace X] [DiskSpace X] {b : Circle → X}

private lemma bus_center [Edge.{u}] (r : Ray X) (hb : Simple b) {a : ℝ}
    (h : ∀ ζ, r.bus (b ζ) = a) :
    r.bus (center b) ≤ a := by
  refine Edge.solvers.mem hb (s := {x | r.bus x ≤ a})
    (isClosed_le (by fun_prop) continuous_const) ?_ ?_ (mem_ball_self zero_lt_one)
  · intro f hf
    refine (r.bus_wCenter f).trans ?_
    simpa using integral_mono
      (loop_integrable (f := fun ζ => r.bus (f ζ)) (by fun_prop)) (integrable_const a) hf
  · rintro _ ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,t,rfl⟩
    refine (r.bus_chord ..).trans ?_
    rw [h,h]
    exact le_of_eq (by ring)

private lemma match_center [Edge.{u}] (l : Line X) (t : ℝ≥0) (c : Circle → X)
    (hb : Simple b)
    (h : ∀ ζ, l.neg.bus (b ζ) = -(t:ℝ) * l.speed^2 ∧ l.pos.bus (c ζ) = 0 ∧
      dist (b ζ) (c ζ) = t * l.speed) :
    Simple c ∧ l.pos.flow t (center b) = center c := by
  have hc : Simple c := by
    rw [show c = fun ζ => l.pos.flow t (b ζ) by
      funext ζ; exact (match_flow _ _ (h ζ).1.le (h ζ).2.1.le (h ζ).2.2.le).symm]
    exact hb.post _
  refine ⟨hc, match_flow _ _
    (bus_center _ hb fun ζ => (h ζ).1) (bus_center _ hc fun ζ => (h ζ).2.1) ?_⟩
  refine (Edge.solvers.distance (Edge.solvers.solves hb) (Edge.solvers.solves hc)).trans ?_
  simp_rw [fun ζ => (h ζ).2.2]
  simp

private lemma center_range [Space Y] [CompleteSpace Y] [WSpace Y] [DiskSpace Y]
    [CenterMap.{u,u}] (hb : Simple b)
    {f : Y → X} (hf : Function.Injective f) (w : WMap f) (hr : ∀ ζ, b ζ ∈ range f) :
    center b ∈ range f := by
  choose g hg using hr
  obtain rfl : b = fun ζ => f (g ζ) := (funext hg).symm
  exact ⟨_, CenterMap.map w (hb.pre hf)⟩

end ThetaGates

namespace ThermalInput

open Circuit GateCosts ThetaGates

variable [InterpolationSystem] [Digit]
    (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    (n : ℕ) (X A Q : Type) [Finite X] [Nonempty X] [Finite A] [AddCommGroup A]
    [Finite Q] [Nonempty Q]
    {D : ℝ}

private lemma laws [Edge.{1}] [CenterMap.{1,1}] (hD : 0 ≤ D) :
    F.BottomLaws n X A Q D hD where
  speed _ := rfl
  independent d d' e h := by
    unfold floorRay
    rw [F.lowerRay_congr n hD d d' e h]
  absorb s d π hd := F.backdrop_absorb _ _ _ _ _ hd
  transport τ u f M hτ := F.bottom_transport _ _ _ _ _ _ hτ
  knot α U s := by
    obtain ⟨l,e,k⟩ := F.mask_line n Q α U hD
    rw [← e]
    have h := k s
    dsimp only at h
    apply match_flow
    · rw [h.1, Real.coe_toNNReal _ (by positivity)]
    · exact h.2.1.le
    · rw [h.2.2, Real.coe_toNNReal _ (by positivity)]
  boundary α U s := by
    intro x y b x' y' r hx
    have i := isometry_pack_right (A := F.page n (X × A × Q)) b
    have w := Supply.wFixed (PreservesInterpolation.wMap_pack (A := F.page n (X × A × Q))) b
    have sx : Simple x := hx.elim id (fun h => h.pre i.injective)
    have sx' : Simple x' := sx.post (· ⊠ b)
    obtain ⟨l,e,k⟩ := F.mask_line n Q α U hD
    have mc := match_center l (1+D).toNNReal y' sx' (by
      intro ζ
      rw [Real.coe_toNNReal _ (by positivity)]
      exact k (s ζ))
    rw [e] at mc
    have sy : Simple y := mc.1.pre i.injective
    have cx := CenterMap.map w sx
    have cy := CenterMap.map w sy
    refine ⟨sx,sx',sy,mc.1,cx.symm,cy.symm,mc.2,?_,?_⟩
    · rw [cx,cy]
      exact mc.2
    intro t
    have bg := F.isometry_backdrop n X A Q
    have bw : WMap (F.backdrop (X := X) (A := A) n Q) :=
      (PreservesInterpolation.wMap_run _).comp ((PreservesInterpolation.wMap_run _).comp ((PreservesInterpolation.wMap_run _).comp
        (Supply.wFixed PreservesInterpolation.wMap_pack _)))
    have tail (z) (hz : z ∈ Set.range (F.backdrop n Q)) :
        r.flow t z ∈ Set.range (F.backdrop n Q) := by
      obtain ⟨z,rfl⟩ := hz
      exact ⟨_, ((F.lowerRay n hD (masked α U)).flow_map bg _ _).symm⟩
    have h (ζ) : x' ζ ∈ Set.range (F.backdrop n Q) := F.quantum_range ..
    exact ⟨tail _ (center_range sx' bg.injective bw h), fun ζ => tail _ (h ζ)⟩

end ThermalInput

open ThetaGates

public theorem ThermalInput.Bottoms.of_prerequisites [Edge.{1}] [CenterMap.{1,1}] :
    ThermalInput.Bottoms := by constructor; intros; apply ThermalInput.laws

end OAI.NumberTheory.Transcendence.PeriodBounds
