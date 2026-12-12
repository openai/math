module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

/-! # Local trivializations of horizontal filtrations

Holomorphic lifts give a local bundle chart for each filtration step.
The Griffiths derivative condition then holds for arbitrary differentiable sections. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter
open scoped _root_.Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A holomorphic family of invertible operators identifies nearby fibers. -/
@[expose] def HasLocalGauge (F : E → Submodule ℂ V) (x : E) : Prop :=
    ∃ g : E → V →L[ℂ] V, AnalyticAt ℂ g x ∧ g x = 1 ∧
      AnalyticAt ℂ (Ring.inverse ∘ g) x ∧
      ∀ᶠ y in 𝓝 x, IsUnit (g y) ∧ (F x).map (g y).toLinearMap = F y

variable {x : E} {F : E → Fil V}

omit [FiniteDimensional ℂ V] in
private lemma inverse_leftInverse {g : V →L[ℂ] V} (h : IsUnit g) :
    Function.LeftInverse (Ring.inverse g : V →L[ℂ] V) g :=
  fun v => DFunLike.congr_fun (Ring.inverse_mul_cancel _ h) v

/-- Each step of a horizontal filtration has a local holomorphic trivialization. -/
theorem Horizontal.hasLocalGauge (h : Horizontal F x) (p : ℤ) :
    HasLocalGauge (fun y => F y p) x := by
  obtain ⟨S, c⟩ := (F x p).exists_isCompl
  let P := ((F x p).projection S c).toContinuousLinearMap
  obtain ⟨t, e, a, m⟩ := h.lift_op (i := p) P (fun v => ((F x p).projectionOnto S c v).property)
  let g y := 1 - P + t y
  have one : g x = 1 := by unfold g; rw [e, sub_add_cancel]
  have unit : IsUnit (g x) := one ▸ isUnit_one
  have an : AnalyticAt ℂ g x := analyticAt_const.add a
  have inv : AnalyticAt ℂ Ring.inverse (g x) := analyticAt_inverse unit.unit
  refine ⟨g, an, one, inv.comp an, ?_⟩
  have stable : ∀ᶠ y in 𝓝 x, IsUnit (g y) :=
    an.continuousAt (Units.isOpen.mem_nhds unit)
  filter_upwards [m, h.rank p, stable] with y hy ry u
  refine ⟨u, Submodule.eq_of_le_of_finrank_le ?_
    (ry.trans_eq ((F x p).equivMapOfInjective (g y).toLinearMap (inverse_leftInverse u).injective).finrank_eq)⟩
  rintro _ ⟨v, hv, rfl⟩
  change v - P v + t y v ∈ _
  rw [show P v = v from Submodule.projection_apply_left c ⟨v, hv⟩, sub_self, zero_add]
  exact hy v

private lemma fderiv_mem_of_eq_zero {G : E → Submodule ℂ V} (h : HasLocalGauge G x)
    {s : E → V} (hs : DifferentiableAt ℂ s x) (m : ∀ᶠ y in 𝓝 x, s y ∈ G y)
    (z : s x = 0) (v) : fderiv ℂ s x v ∈ G x := by
  obtain ⟨g, -, one, a, on⟩ := h
  let u := Ring.inverse ∘ g
  have one' : u x = 1 := by simp [u, one]
  let t y := u y (s y)
  have dt : fderiv ℂ t x v = fderiv ℂ s x v := by
    change AnalyticAt ℂ u x at a
    rw [fderiv_clm_apply a.differentiableAt hs, z, one', map_zero, add_zero]
    rfl
  rw [← dt]
  obtain ⟨S, c⟩ := (G x).exists_isCompl
  let P := ((G x).projection S c).toContinuousLinearMap
  have e : t =ᶠ[𝓝 x] P ∘ t := by
    filter_upwards [m, on] with y my hy
    rw [← hy.2] at my
    obtain ⟨b, hb, he⟩ := my
    have : t y = b := by unfold t; rw [← he]; exact inverse_leftInverse hy.1 b
    rw [Function.comp_apply, this]
    exact (Submodule.projection_apply_left c ⟨b, hb⟩).symm
  rw [e.fderiv_eq, fderiv_comp x P.differentiableAt (a.differentiableAt.clm_apply hs), P.fderiv]
  exact ((G x).projectionOnto S c _).property

/-- Transversality applies to every differentiable section. -/
theorem Horizontal.fderiv_mem_prev (h : Horizontal F x) (anti : Antitone (F x))
    (p : ℤ) (s : E → V) (hs : DifferentiableAt ℂ s x)
    (m : ∀ᶠ y in 𝓝 x, s y ∈ F y p) (v : E) :
    fderiv ℂ s x v ∈ F x (p - 1) := by
  obtain ⟨t, ht, e, d⟩ := h.lift p _ m.self_of_nhds
  have hm := fderiv_mem_of_eq_zero (h.hasLocalGauge p) (hs.sub ht.hol.differentiableAt)
    ((m.and ht.mem).mono fun y hy => (F y p).sub_mem hy.1 hy.2) (sub_eq_zero.mpr e.symm) v
  rw [fderiv_sub hs ht.hol.differentiableAt, sub_apply] at hm
  simpa only [sub_add_cancel] using
    (F x (p - 1)).add_mem (anti (show p - 1 ≤ p by omega) hm) (d v)

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
