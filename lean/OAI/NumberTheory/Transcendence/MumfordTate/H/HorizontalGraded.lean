module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.HorizontalGauge
import OAI.NumberTheory.Transcendence.Shared.Rank

/-! # Quotients of horizontal filtrations

Local lifts with constant intersection ranks give induced horizontal filtrations
on fixed subquotients. -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Module
open scoped _root_.Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {x : E} {F : E → Fil V} {W : Submodule ℂ V}

private lemma exists_projection_preserving (S W : Submodule ℂ V) :
    ∃ P : V →L[ℂ] V, (∀ v, P v ∈ S) ∧ (∀ v ∈ S, P v = v) ∧ ∀ v ∈ W, P v ∈ W := by
  obtain ⟨H, c⟩ := exists_isCompl (W ⊓ S)
  have hd : Disjoint (H ⊓ W) S := by
    rw [disjoint_iff, inf_assoc, c.symm.inf_eq_bot]
  obtain ⟨K, k, d⟩ := hd.exists_isCompl
  refine ⟨(S.projection K d.symm).toContinuousLinearMap,
    fun v => ((S.projectionOnto K d.symm) v).property,
    fun v hv => Submodule.projection_apply_left d.symm ⟨v, hv⟩, ?_⟩
  intro v hv
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ W ⊓ S ⊔ H by rw [c.sup_eq_top]; trivial)
  have kt := k ⟨ht, (W.add_mem_iff_right hs.1).mp hv⟩
  change S.projection _ _ (s + t) ∈ W
  rw [map_add, Submodule.projection_apply_of_mem_right _ kt, add_zero,
    Submodule.projection_apply_of_mem_left _ hs.2]
  exact hs.1

private lemma exists_lift_inf {S : E → Submodule ℂ V} (h : HasLocalGauge S x)
    (r : ∀ᶠ y in 𝓝 x, finrank ℂ ↥(S y ⊓ W) = finrank ℂ ↥(S x ⊓ W))
    (v : V) (hv : v ∈ S x ⊓ W) :
    ∃ s : E → V, AnalyticAt ℂ s x ∧ s x = v ∧ ∀ᶠ y in 𝓝 x, s y ∈ S y ⊓ W := by
  have := FiniteDimensional.complete ℂ V
  obtain ⟨g, a, e, -, m⟩ := h
  obtain ⟨P, mem, fix, pw⟩ := exists_projection_preserving (S x) W
  let R y := 1 - P + P * g y
  have ex : R x = 1 := by simp [R, e]
  have u : IsUnit (R x) := ex.symm ▸ isUnit_one
  have an : AnalyticAt ℂ R x := analyticAt_const.add (analyticAt_const.mul a)
  have unit : ∀ᶠ y in 𝓝 x, IsUnit (R y) :=
    an.continuousAt (Units.isOpen.mem_nhds u)
  have ai : AnalyticAt ℂ Ring.inverse (R x) := analyticAt_inverse u.unit
  refine ⟨fun y => (g y * Ring.inverse (R y)) v,
    ((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp (a.mul (ai.comp an)),
    by simp [e, ex], ?_⟩
  filter_upwards [unit, m, r] with y u hm r
  let D := R y * Ring.inverse (g y)
  have left : Function.LeftInverse (g y * Ring.inverse (R y)) D := by
    intro z
    change (g y * Ring.inverse (R y) * (R y * Ring.inverse (g y))) z = _
    rw [← mul_assoc, mul_assoc (g y), Ring.inverse_mul_cancel _ u, mul_one,
      Ring.mul_inverse_cancel _ hm.1]
    rfl
  have le : (S y ⊓ W).map D.toLinearMap ≤ S x ⊓ W := by
    rintro _ ⟨z, hz, rfl⟩
    have dz : D z = P z := by
      obtain ⟨z, hzx, rfl⟩ := hm.2.symm ▸ hz.1
      change R y ((Ring.inverse (g y) * g y) z) = _
      rw [Ring.inverse_mul_cancel _ hm.1]
      change z - P z + P (g y z) = _
      rw [fix z hzx, sub_self, zero_add]; rfl
    change D z ∈ _
    rw [dz]
    exact ⟨mem _, pw _ hz.2⟩
  obtain ⟨z, hz, rfl⟩ := (Submodule.eq_of_le_of_finrank_le le (r.symm.trans
    ((S y ⊓ W).equivMapOfInjective D.toLinearMap left.injective).finrank_eq).le).symm ▸ hv
  exact (left z).symm ▸ hz

/-- Intersecting with a fixed subspace and passing to its quotient preserves horizontality when the relevant dimensions are locally constant. -/
theorem Horizontal.graded {U : Submodule ℂ V}
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (h : Horizontal F x) (anti : Antitone (F x))
    (w : ∀ p, ∀ᶠ y in 𝓝 x, finrank ℂ ↥(F y p ⊓ W) = finrank ℂ ↥(F x p ⊓ W))
    (u : ∀ p, ∀ᶠ y in 𝓝 x, finrank ℂ ↥(F y p ⊓ U) = finrank ℂ ↥(F x p ⊓ U))
    (proj : V →ₗ[ℂ] Q) (kernel : W ⊓ proj.ker = U) :
    Horizontal (fun y p => (F y p ⊓ W).map proj) x where
  rank p := by
    filter_upwards [w p, u p] with y hw hu
    have hx := proj.finrank_map_add_finrank_inf_ker (F x p ⊓ W)
    have hy := proj.finrank_map_add_finrank_inf_ker (F y p ⊓ W)
    rw [inf_assoc, kernel] at hx hy
    omega
  lift p v hv := by
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨s, a, rfl, m⟩ := exists_lift_inf (h.hasLocalGauge p) (w p) v hv
    let q := proj.toContinuousLinearMap
    refine ⟨q ∘ s, ⟨(q.analyticAt _).comp a,
      m.mono fun y hy => ⟨_, hy, rfl⟩⟩, rfl, fun t => ?_⟩
    rw [fderiv_comp x q.differentiableAt a.differentiableAt, q.fderiv]
    refine ⟨_, ⟨h.fderiv_mem_prev anti p s a.differentiableAt (m.mono fun _ hm => hm.1) t, ?_⟩, rfl⟩
    obtain ⟨P, mem, fix, -⟩ := exists_projection_preserving W W
    have e : s =ᶠ[𝓝 x] P ∘ s := m.mono fun _ hm => (fix _ hm.2).symm
    rw [e.fderiv_eq, fderiv_comp x P.differentiableAt a.differentiableAt, P.fderiv]
    exact mem _

/-- A subquotient can be represented by a projection onto a subspace of the ambient space. -/
theorem exists_quotient_projection {U : Submodule ℂ V} (le : U ≤ W) :
    ∃ (Q : Submodule ℂ V) (proj : V →ₗ[ℂ] Q),
      W ⊓ proj.ker = U ∧ W.map proj = ⊤ ∧ FiniteDimensional ℂ Q := by
  obtain ⟨H, c⟩ := exists_isCompl W
  obtain ⟨Q, d⟩ := exists_isCompl (H ⊔ U)
  let p := Q.projectionOnto _ d.symm
  have ker := Submodule.ker_projectionOnto d.symm
  refine ⟨Q, p, ?_, top_unique ?_, inferInstance⟩
  · unfold p
    rw [ker, ← inf_sup_assoc_of_le _ le, c.inf_eq_bot, bot_sup_eq]
  · intro q _
    obtain ⟨w, hw, u, hu, e⟩ := Submodule.mem_sup.mp
      (show q.val ∈ W ⊔ H by rw [c.sup_eq_top]; trivial)
    have z : p u = 0 := LinearMap.mem_ker.mp
      (ker.symm ▸ (show H ≤ H ⊔ U from le_sup_left) hu)
    exact ⟨w, hw, by rw [← add_zero (p w), ← z, ← map_add, e]; exact
      Submodule.projectionOnto_apply_left _ _⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
