module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Dry
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Ultra

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local
open Filter Topology
open scoped Classical

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]

variable [CompleteSpace K]

private def read : (Gal(L/K) → K) ≃L[K] L :=
  (IsGalois.normalBasis K L).equivFun.symm.toContinuousLinearEquiv

private lemma read_shift (g : Gal(L/K)) (x : Gal(L/K) → K) :
    read (shift g x) = g (read x) := by
  change (IsGalois.normalBasis K L).equivFun.symm (shift g x) =
    g ((IsGalois.normalBasis K L).equivFun.symm x)
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul, Equiv.coe_mulLeft, shift, inv_mul_cancel_left,
    IsGalois.normalBasis_apply (g*h), IsGalois.normalBasis_apply h]
  rfl

variable [IsUltrametricDist K]

private lemma cube {B : Set L} (hb : B ∈ 𝓝 0) :
    ∃ (A : AddSubgroup K) (r : (Gal(L/K) → A) →+ L),
      Function.Injective r ∧ Set.range r ∈ 𝓝 0 ∧
      (∀ x, r x ∈ B) ∧
      ∀ g x, r (shift g x) = g (r x) := by
  have t : Tendsto (read (K := K) (L := L)) (𝓝 0) (𝓝 0) := by
    simpa using (read (K:=K) (L:=L)).continuous.tendsto 0
  obtain ⟨ε, hε, w⟩ := Metric.mem_nhds_iff.mp (t hb)
  let A : AddSubgroup K := {
    carrier := {x | ‖x‖ < ε}
    zero_mem' := by simpa
    add_mem' := fun hx hy =>
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
    neg_mem' := by simp }
  let r : (Gal(L/K) → A) →+ L := {
    toFun x := read (fun g => (x g).val)
    map_zero' := map_zero _
    map_add' x y := map_add _ (fun g => (x g).val) (fun g => (y g).val) }
  refine ⟨A, r, ?_, ?_, ?_, fun g x => read_shift g (fun h => (x h).val)⟩
  · exact fun _ _ h => funext fun g ↦ Subtype.ext (congrFun (read.injective h) g)

  · have s : Tendsto (read (K:=K) (L:=L)).symm (𝓝 0) (𝓝 0) := by
      simpa using (read (K:=K) (L:=L)).symm.continuous.tendsto 0
    filter_upwards [s (Metric.ball_mem_nhds _ hε)] with x hx
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] at hx
    exact ⟨fun g ↦ ⟨_, hx g⟩, read.apply_symm_apply x⟩
  · intro x
    refine w (a := fun g => (x g).val) ?_
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
    exact fun g => (x g).property

open NormedSpace Additive
variable [CharZero K] [CompleteSpace L]

lemma orbit
    (hr : 0 < (expSeries K L).radius)
    {T : Set L} (ht : T ∈ 𝓝 1) :
    ∃ (A : AddSubgroup K) (r : (Gal(L/K) → A) →+ Additive Lˣ),
      Function.Injective r ∧
      Set.range (fun x => toMul (r x)) ∈ 𝓝 1 ∧
      (∀ x, ((toMul (r x) : Lˣ) : L) ∈ T) ∧
      ∀ g x, toMul (r (shift g x)) = g • toMul (r x) := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl K L : L →L[K] L) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos hr
  have m : map exp (𝓝 (0 : L)) = 𝓝 1 := by simpa using h.map_nhds_eq_of_equiv
  obtain ⟨A, c, hc, n, small, sync⟩ := cube (K := K)
    (inter_mem (Metric.eball_mem_nhds _ hr)
      (inter_mem h.eventually_left_inverse (mem_map.mp (m.symm ▸ ht))))
  let r : (Gal(L/K) → A) →+ Additive Lˣ := {
    toFun x := ofMul (isUnit_exp_of_mem_ball (small x).1).unit
    map_zero' := toMul.injective <| Units.ext <| show exp (c 0) = 1 by simp
    map_add' x y := toMul.injective <| Units.ext <| show exp (c (x+y)) = exp (c x) * exp (c y) by
      rw [map_add, exp_add_of_mem_ball (small x).1 (small y).1] }

  refine ⟨A, r, ?_, ?_, fun x ↦ (small x).2.2, ?_⟩
  · intro x y e
    have e' : exp (c x) = exp (c y) := congrArg (fun z ↦ (toMul z : Lˣ).val) e
    exact hc <| ((small x).2.1.symm.trans (congrArg _ e')).trans (small y).2.1
  · have j : Tendsto Units.val (𝓝 (1 : Lˣ)) (𝓝 1) :=
      Units.continuous_val.tendsto 1
    rw [← m] at j
    filter_upwards [j (image_mem_map n)] with u hu
    obtain ⟨_, ⟨x, rfl⟩, e⟩ := hu
    exact ⟨x, Units.ext e⟩
  · intro g x
    have cg : Continuous g :=
      g.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    refine Units.ext (show exp (c (shift g x)) = g (exp (c x)) from ?_)
    rw [sync, map_exp_of_mem_ball g cg _ (small x).1]
