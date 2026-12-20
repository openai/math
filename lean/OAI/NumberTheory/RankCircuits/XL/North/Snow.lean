module
public import OAI.NumberTheory.RankCircuits.XL.North.High
public import OAI.NumberTheory.RankCircuits.XL.North.Full
import Mathlib.Analysis.Normed.Group.Ultra

/-! Realising the complex numbers as an algebraic closure of a
completed unramified field. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

namespace Aux

private abbrev tameFloor := IntermediateField.fixedField (inertia p)

private def waterline := (tameFloor p).toSubfield.map (i p)

def Dew : Subfield (Cap p) := (waterline p).topologicalClosure

lemma dew_closed : IsClosed (Dew p : Set (Cap p)) := isClosed_closure

lemma dew_i {x : QL p} (h : ∀ g ∈ inertia p, g x = x) : i p x ∈ Dew p :=
  subset_closure (s := (waterline p : Set (Cap p))) ⟨x,(IntermediateField.mem_fixedField_iff ..).mpr h,rfl⟩

lemma climb_dew (g : GLoc p) : Set.MapsTo (climb p g) (Dew p) (Dew p) := by
  suffices Set.MapsTo (climb p g) (waterline p) (waterline p) from
    this.closure (climb_isometry p g).continuous
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨g x, (IntermediateField.mem_fixedField_iff ..).mpr fun t ht => ?_,
    (climb_i p g x).symm⟩
  have e := (IntermediateField.mem_fixedField_iff (inertia p) x).mp hx _
    (Subgroup.Normal.conj_mem' (H := inertia p) (by infer_instance) _ ht g)
  simpa using congrArg g e

lemma alg_i (x : QL p) : IsAlgebraic (Dew p) (i p x) := by
  let j := ((i p).comp (algebraMap ℚ_[p] (QL p))).codRestrict (Dew p)
    (fun a => dew_i p fun g _ => g.commutes a)
  exact IsAlgebraic.ringHom_of_comp_eq j (i p) (Algebra.IsAlgebraic.isAlgebraic x) j.injective
    (RingHom.ext fun _ => rfl)

open Cardinal

private lemma arch_iso {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (h : #K = 𝔠) (j : QB →+* K) :
    ∃ e : ℂ ≃ₐ[ℚ] K, ∀ x : QB, e (arch x) = j x := by
  let := j.toAlgebra
  obtain ⟨e⟩ := sky_isomorphism h
  obtain ⟨s,hs⟩ := surjective_resC (e.symm.restrictNormal QB)
  refine ⟨s.trans e, fun x => ?_⟩
  rw [AlgEquiv.trans_apply, ← arch_resC, hs, e.symm.restrictNormal_commutes, e.apply_symm_apply]
  rfl

private lemma exists_into :
    ∃ f : ℂ →+* Cap p, (∀ x, f (arch x) = i p (via p x)) ∧
      (∀ y, y ∈ Set.range f ↔ IsAlgebraic (Dew p) y) := by
  let L := algebraicClosure (Dew p) (Cap p)
  let j := (i p).codRestrict L (fun x => mem_algebraicClosure_iff.mpr (alg_i p x))
  have hL : #↥L = 𝔠 := by
    have ub := mk_closure_le_pow _ (dense_i p)
    rw [mk_QL, continuum_power_aleph0] at ub
    refine le_antisymm ((mk_le_of_injective Subtype.val_injective).trans ub) ?_
    rw [← mk_QL p]
    exact mk_le_of_injective j.injective
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (Dew p)
  obtain ⟨e,he⟩ := arch_iso hL (j.comp (via p))
  refine ⟨(algebraMap L (Cap p)).comp e.toAlgHom.toRingHom,
    fun x => congrArg Subtype.val (he x), fun y => ?_⟩

  constructor
  · rintro ⟨x,rfl⟩
    exact mem_algebraicClosure_iff.mp (e x).2
  · intro h
    obtain ⟨x,hx⟩ := e.surjective ⟨y,mem_algebraicClosure_iff.mpr h⟩
    exact ⟨x,congrArg Subtype.val hx⟩

def into : ℂ →+* Cap p := (exists_into p).choose

lemma into_arch (x : QB) : into p (arch x) = i p (via p x) := (exists_into p).choose_spec.1 x

lemma range_into (y : Cap p) : y ∈ Set.range (into p) ↔ IsAlgebraic (Dew p) y :=
  (exists_into p).choose_spec.2 y

lemma alg_into (x : ℂ) : IsAlgebraic (Dew p) (into p x) := (range_into p _).mp ⟨x,rfl⟩

lemma dew_range {y : Cap p} (hy : y ∈ Dew p) : y ∈ Set.range (into p) :=
  (range_into p y).mpr (isAlgebraic_algebraMap (x := (⟨y,hy⟩ : Dew p)))

lemma lands {A : Type*} [Field A] (j : A →+* Cap p)
    (h : ∀ a, IsAlgebraic (Dew p) (j a)) :
    ∃ f : A →+* ℂ, ∀ a, into p (f a) = j a := by
  choose f hf using fun a => (range_into p _).mpr (h a)
  refine ⟨⟨⟨⟨f,?_⟩,?_⟩,?_,?_⟩,hf⟩ <;> intros <;>
    apply (into p).injective <;> simp [hf]

end Aux
open Aux

/-- Inclusion of the local algebraic closure in the larger field.
Works with arch; not inverse to beam. -/
def pour : QL p →+* ℂ := (lands p _ (alg_i p)).choose

lemma into_pour (x : QL p) : into p (pour p x) = i p x := (lands p _ (alg_i p)).choose_spec x

lemma pour_via (x : QB) : pour p (via p x) = arch x :=
  (into p).injective (by rw [into_pour, into_arch])

def v : AbsoluteValue ℂ ℝ := (NormedField.toAbsoluteValue (Cap p)).comp (into p).injective

lemma v_eq (x : ℂ) : v p x = ‖into p x‖ := by rfl

lemma v_nonarch : IsNonarchimedean (v p) := by
  intro x y
  rw [v_eq, v_eq, v_eq, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

lemma v_pour (x : QL p) : v p (pour p x) = ‖x‖ := by
  rw [v_eq, into_pour]
  exact norm_algebraMap' _ x

lemma v_arch (x : QB) : v p (arch x) = ‖via p x‖ := by rw [← pour_via p, v_pour]

lemma approx (x : ℂ) {ε : ℝ} (he : 0 < ε) : ∃ y, v p (x - pour p y) < ε := by
  obtain ⟨y,hy⟩ := Metric.denseRange_iff.mp (dense_i p) (into p x) ε he
  exact ⟨y, by rwa [v_eq, map_sub, into_pour, ← dist_eq_norm]⟩

/-- Complete unramified base field. -/
def snow : Subfield ℂ := (Dew p).comap (into p)

lemma snow_mem (x : ℂ) : x ∈ snow p ↔ into p x ∈ Dew p := Iff.rfl

lemma pour_mem_snow {x : QL p} (h : ∀ g ∈ inertia p, g x = x) : pour p x ∈ snow p := by
  rw [snow_mem, into_pour]
  exact dew_i p h

lemma approx_snow {x : ℂ} (hx : x ∈ snow p) {ε : ℝ} (he : 0 < ε) :
    ∃ y : QL p, (∀ g ∈ inertia p, g y = y) ∧ v p (x - pour p y) < ε := by
  change into p x ∈ closure (Aux.waterline p : Set (Cap p)) at hx
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hx ε he
  exact ⟨y, (IntermediateField.mem_fixedField_iff (inertia p) y).mp hy,
    by rwa [v_eq, map_sub, into_pour, ← dist_eq_norm]⟩

scoped instance : Algebra.IsAlgebraic (snow p) ℂ := by
  let j := ((into p).comp (snow p).subtype).codRestrict (Dew p) (fun x => x.2)
  constructor
  intro x
  refine IsAlgebraic.of_ringHom_of_comp_eq j (into p) (alg_into p x) ?_
    (into p).injective (RingHom.ext (fun _ => rfl))
  rintro ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := dew_range p hy
  exact ⟨⟨z,hy⟩,rfl⟩

abbrev Complete := Total (v p)

lemma complete_snow : Complete p (snow p) := by
  have ht := (total_iff (Dew p)).mpr ((dew_closed p).completeSpace_coe)
  intro b hb hb' s hs
  obtain ⟨y,hy,h⟩ := ht b hb hb' (fun n => into p (s n)) fun n =>
    ⟨(hs n).1, by rw [← map_sub]; exact (hs n).2⟩
  obtain ⟨x,rfl⟩ := dew_range p hy
  exact ⟨x,hy,fun n => by rw [v_eq, map_sub]; exact h n⟩

namespace Aux

lemma climbs (g : GLoc p) : ∃ f : ℂ →+* ℂ, ∀ x, into p (f x) = climb p g (into p x) := by
  let j := ((climb p g).comp (Dew p).subtype).codRestrict (Dew p)
    (fun x => climb_dew p g x.2)
  exact lands p ((climb p g).comp (into p)) fun x =>
    IsAlgebraic.ringHom_of_comp_eq j (climb p g) (alg_into p x) j.injective
      (RingHom.ext fun _ => rfl)

end Aux

lemma exists_lift (g : GLoc p) :
    ∃ f : ℂ →+* ℂ, (∀ x, f (pour p x) = pour p (g x)) ∧
      (∀ x, v p (f x) = v p x) ∧ (∀ x ∈ snow p, f x ∈ snow p) := by
  obtain ⟨f,hf⟩ := climbs p g
  refine ⟨f,fun x => (into p).injective ?_,fun x => ?_,fun x hx => ?_⟩
  · rw [hf, into_pour, into_pour, climb_i]
  · rw [v_eq, v_eq, hf]
    simpa using (climb_isometry p g).dist_eq (into p x) 0
  · rw [snow_mem, hf]
    exact climb_dew p g hx
