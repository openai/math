module
public import OAI.Yamabe.TorusCap.NullHomotopy
public import OAI.Yamabe.Monopole.SpinGaugeLie
public import OAI.Yamabe.Manifolds.SmoothApproximation
public import OAI.Yamabe.Manifolds.Lie.Model
public import OAI.Yamabe.Manifolds.BumpExistence
public import OAI.Yamabe.Manifolds.SmoothGroupHom.BoundarySurjectivity

namespace OAI

/-!
Component tests for spaces of maps to the gauge group.

It suffices to evaluate the maps; to know density of smooth maps;
and to include smooth families. We use the smooth homotopy theorem
of the HasSmoothBumps library on a dense subspace.
-/

set_option autoImplicit false

public section

namespace Yamabe.TorusCap.Marking.ReferenceSolution

section
variable {X H G : Type*} [TopologicalSpace X]
  [TopologicalSpace H] [LocallyPathConnectedSpace H] [One H]
  [TopologicalSpace G] [One G]

/-- Detecting membership in the component of 1 in a mapping space.

We have a more regular dense subspace; nullhomotopies of its
elements can be realized by paths in the space.
-/
theorem component_iff
    (j : H → X → G)
    (hj : Continuous ↿j)
    (one : ∀ x, j 1 x = 1)
    {A : Set H} (dense : Dense A)
    (lift : ∀ u ∈ A, HomotopicToOne (j u) → Joined u 1)
    (h : H) :
    h ∈ connectedComponent 1 ↔ HomotopicToOne (j h) := by
  have propagate {u v : H} (hu : HomotopicToOne (j u)) (huv : Joined u v) : HomotopicToOne (j v) := by
    obtain ⟨p⟩ := huv.symm
    apply hu.of_homotopy (fun z => j (p z.1) z.2)
    · exact hj.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)
    · simp
    · simp
  rw [← pathComponent_eq_connectedComponent]
  refine ⟨propagate ?_, ?_⟩
  · exact HomotopicToOne.one.congr (fun x => (one x).symm)
  intro hn
  obtain ⟨u, hh, hu⟩ := dense.inter_open_nonempty _ (.pathComponent h)
    ⟨h, mem_pathComponent_self h⟩
  exact (Joined.trans hh (lift u hu (propagate hn hh))).symm

end

open Manifolds Monopole
open scoped LieCharts

variable {X H : Type} [TopologicalSpace X]

theorem cNull_gauge_iff (u : X → GaugeGroup) :
    HomotopicToOne (fun x => SpinGaugeGroup.gauge (u x)) ↔ HomotopicToOne u := by
  constructor
  · intro h
    exact (h.map (g := fun _ => SpinGaugeGroup.vert)
      (SpinGaugeGroup.smooth_vert.continuous.comp continuous_snd)
      (fun _ => SpinGaugeGroup.vert_one)).congr fun _ => SpinGaugeGroup.vert_gauge _
  · intro h
    exact h.map (g := fun _ => SpinGaugeGroup.gauge)
      (SpinGaugeGroup.gauge.continuous.comp continuous_snd) (fun _ => map_one _)

variable [Space X] [HasSmoothBumps ⊤ X] [SecondCountableTopology X]
variable [TopologicalSpace H] [LocallyPathConnectedSpace H] [One H]

/-- Apply the mapping space criterion to gauge group-valued maps. -/
theorem gauge_component_iff
    (j : H → X → GaugeGroup)
    (inj : Function.Injective j)
    (hj : Continuous ↿j)
    (one : ∀ x, j 1 x = 1)
    (dense : Dense {u | Smooth ⊤ (j u)})
    (lift : ∀ F : ℝ × X → GaugeGroup, Smooth ⊤ F →
      ∃ p : ℝ → H, Continuous p ∧ ∀ t x, j (p t) x = F (t,x))
    (u : H) :
    u ∈ connectedComponent 1 ↔ HomotopicToOne (j u) := by
  apply component_iff j hj one dense
  intro v hv hn
  change Smooth ⊤ (j v) at hv

  obtain ⟨F, sF, h0, h1⟩ := exists_smooth_homotopy hv smooth_const
    ((HomotopicToOne.iff_homotopic ⟨_, hv.continuous⟩).mp hn)
  obtain ⟨p, cp, hp⟩ := lift F sF
  have p0 : p 0 = v := inj (funext fun x => (hp 0 x).trans (h0 x))
  have p1 : p 1 = 1 := inj (funext fun x => (hp 1 x).trans ((h1 x).trans (one x).symm))
  exact ⟨⟨⟨_, cp.comp continuous_subtype_val⟩, p0, p1⟩⟩

/-- Same, for spin gauge group-valued gauges. -/
theorem comb_component_iff
    (j : H → X → SpinGaugeGroup)
    (inj : Function.Injective j)
    (hj : Continuous ↿j)
    (one : ∀ x, j 1 x = 1)
    (rot : ∀ u x, SpinGaugeGroup.rot (j u x) = 1)
    (dense : Dense {u | Smooth ⊤ (j u)})
    (lift : ∀ F : ℝ × X → SpinGaugeGroup, Smooth ⊤ F → (∀ x, SpinGaugeGroup.rot (F x) = 1) →
      ∃ p : ℝ → H, Continuous p ∧ ∀ t x, j (p t) x = F (t,x))
    (u : H) :
    u ∈ connectedComponent 1 ↔ HomotopicToOne (j u) := by
  let k (u : H) (x : X) := SpinGaugeGroup.vert (j u x)
  have e (u : H) (x : X) : SpinGaugeGroup.gauge (k u x) = j u x := by
    unfold k
    rw [SpinGaugeGroup.gauge_vert, rot, map_one, inv_one, mul_one]
  rw [← funext (e u), cNull_gauge_iff]

  apply gauge_component_iff
  · intro u v h
    apply inj
    funext x
    rw [← e, ← e, h]
  · exact SpinGaugeGroup.smooth_vert.continuous.comp hj
  · intro x
    dsimp only [k]
    rw [one, SpinGaugeGroup.vert_one]
  · apply dense.mono
    intro v hv
    change Smooth ⊤ (j v) at hv
    exact SpinGaugeGroup.smooth_vert.comp hv
  · intro F sF
    obtain ⟨p, cp, hp⟩ := lift _ (SpinGaugeGroup.gauge.smooth.comp sF)
      (fun x => SpinGaugeGroup.rot_gauge _)
    refine ⟨p, cp, fun t x => ?_⟩
    exact (congrArg SpinGaugeGroup.vert (hp t x)).trans (SpinGaugeGroup.vert_gauge _)

end Yamabe.TorusCap.Marking.ReferenceSolution

end

end OAI
