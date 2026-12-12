module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.RootComponents
public import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Lifting coordinates to a fixed component

For a continuous family of solutions over a connected space, if
one lies on the component then they all do. This lifts analytic
families too.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

lemma continuous_connected {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (x : T) (e : C(T, ℂ)) (h : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hm (t : T) : e t = 0 ∨ e t = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (h.map (ContinuousMap.evalAlgHom ℂ ℂ t))
  have he (t : T) : e t = e x :=
    isPreconnected_univ.constant_of_mapsTo
      ((Set.finite_singleton 1).insert (0 : ℂ)).isDiscrete e.continuous.continuousOn
      (fun y _ => hm y) trivial trivial
  exact (hm x).imp (fun h => DFunLike.ext _ _ fun t => (he t).trans h)
    fun h => DFunLike.ext _ _ fun t => (he t).trans h

namespace Equations.Face

variable {ι σ : Type} [Fintype ι] {idx : σ → ι} {e : Equations idx}
variable {E : Type} [Field E] [Algebra E ℂ]
variable {A : Type} [CommRing A] [Algebra E A] {a : ι → A} {T : Type}

lemma lift_continuous [TopologicalSpace T] [PreconnectedSpace T] (ha : e.Face E a)
    {b : T → ι → ℂ} (hc : Continuous b) (hs : ∀ t, e.Solves (b t ∘ idx) (b t))
    (t₀ : T) (x : A →ₐ[E] ℂ) (hx : x ∘ a = b t₀) :
    ∃ y : T → A →ₐ[E] ℂ, (∀ t, y t ∘ a = b t) ∧ ∀ f, Continuous (fun t => y t f) := by
  let u (i) : C(T,ℂ) := ⟨_, (continuous_apply i).comp hc⟩
  let v (t : T) := ContinuousMap.evalAlgHom E ℂ t
  have : e.Solves (u ∘ idx) u := by
    refine ⟨(ContinuousMap.isUnit_iff_forall_isUnit _).mpr fun t => ?_, fun i => ?_⟩
    · change IsUnit ((v t).toRingHom (e.den u))
      rw [map_den]
      exact (hs t).good
    · apply DFunLike.ext
      intro t
      change (v t).toRingHom _ = 0
      rw [map_value]
      exact (hs t).value i
  obtain ⟨g, hg⟩ := ha.of_hit this (continuous_connected t₀) x (v t₀) hx
  exact ⟨fun t => (v t).comp g, fun t => congrArg (v t ∘ ·) hg, fun f => (g f).continuous⟩

variable [NormedAddCommGroup T] [NormedSpace ℂ T]

open MvPolynomial

lemma analytic (ha : e.Face E a) {y : T → A →ₐ[E] ℂ} {t : T}
    (hy : ∀ i, AnalyticAt ℂ (fun s => y s (a i)) t) (f : A) :
    AnalyticAt ℂ (fun s => y s f) t := by
  obtain ⟨n, P, hP⟩ := ha.fraction f
  have hd : IsUnit (e.den a) := ha.solves.good
  have hden : AnalyticAt ℂ (fun s => y s (e.den a)) t := by
    have h : AnalyticAt ℂ (fun s => e.den (y s ∘ a)) t :=
      .aeval_mvPolynomial (fun j => hy (idx j)) e.D
    exact h.congr (Filter.Eventually.of_forall fun s => (map_den a (y s).toRingHom).symm)
  have hnum : AnalyticAt ℂ (fun s => aeval (y s ∘ a) P) t := .aeval_mvPolynomial hy _
  apply (hnum.div (hden.pow n) ((hd.map (y t)).pow n).ne_zero).congr
  refine Filter.Eventually.of_forall fun s => ?_
  apply (div_eq_iff ((hd.map (y s)).pow n).ne_zero).mpr
  rw [← map_pow, ← map_mul, hP, comp_aeval_apply]
  rfl

lemma lift_analytic (ha : e.Face E a)
    {U : Set T} (ho : IsOpen U) (hc : IsPreconnected U)
    {b : T → ι → ℂ} (hb : AnalyticOnNhd ℂ b U) (hs : ∀ t ∈ U, e.Solves (b t ∘ idx) (b t))
    {t₀ : T} (ht₀ : t₀ ∈ U) (x : A →ₐ[E] ℂ) (hx : x ∘ a = b t₀) :
    ∃ y : T → A →ₐ[E] ℂ, (∀ t ∈ U, y t ∘ a = b t) ∧
      ∀ f, AnalyticOnNhd ℂ (fun t => y t f) U := by
  classical
  have := isPreconnected_iff_preconnectedSpace.mp hc
  obtain ⟨z, hz, -⟩ := ha.lift_continuous (continuousOn_iff_continuous_domRestrict.mp hb.continuousOn)
    (fun t => hs t t.prop) ⟨t₀, ht₀⟩ x hx
  let y (t : T) := if h : t ∈ U then z ⟨t, h⟩ else x
  have hy (t) (ht : t ∈ U) : y t ∘ a = b t := by
    simp only [y, dite_eq_left ht]
    exact hz _
  have ha' : AnalyticOnNhd ℂ (fun t => y t ∘ a) U :=
    hb.congr ho (fun t ht => (hy t ht).symm)
  exact ⟨y, hy, fun f t ht => ha.analytic (analyticAt_pi_iff.mp (ha' t ht)) f⟩

end Equations.Face

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
