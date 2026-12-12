module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHField
public import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Residue fields

We regard the residue fields of all subfields as subfields of the ambient
residue field. Use the place API to relate elements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

open RZ IsLocalRing

abbrev O (v : Valuation Ω Γ) := v.valuationSubring
abbrev k (v : Valuation Ω Γ) := ResidueField (O v)
abbrev place (v : Valuation Ω Γ) := Place.res (O v)

abbrev Reduces (v : Valuation Ω Γ) := (place v).Maps

variable {x y : Ω} {a b : k v}

lemma reduces_iff : Reduces v x a ↔ ∃ h : v x ≤ 1, residue (O v) ⟨x,h⟩ = a :=
  Place.ofValuation_maps _

lemma Reduces.le (h : Reduces v x a) : v x ≤ 1 :=
  (reduces_iff.mp h).choose

lemma reduces (h : v x ≤ 1) : ∃ a, Reduces v x a :=
  ⟨_, reduces_iff.mpr ⟨h,rfl⟩⟩

lemma reduces_zero : Reduces v x 0 ↔ v x < 1 := by
  simp only [reduces_iff, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact ⟨fun h => h.choose_spec, fun h => ⟨h.le,h⟩⟩

lemma reduces_ne (h : Reduces v x a) : a ≠ 0 ↔ v x = 1 := by
  rw [le_antisymm_iff, and_iff_right h.le, ← not_lt, ← reduces_zero]
  exact not_congr ⟨fun e => e ▸ h, h.unique⟩

lemma reduces_sum {ι : Type} {f : ι → Ω} {g : ι → k v} {s : Finset ι}
    (h : ∀ i ∈ s, Reduces v (f i) (g i)) :
    Reduces v (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (place v).zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

def res (v : Valuation Ω Γ) (K : Subfield Ω) : Subfield (k v) where
  carrier := {a | ∃ x ∈ K, Reduces v x a}
  zero_mem' := ⟨0, zero_mem _, (place v).zero⟩
  one_mem' := ⟨1, one_mem _, (place v).one⟩
  add_mem' := fun ⟨_, hx,h⟩ ⟨_, hy,g⟩ => ⟨_, add_mem hx hy, h.add g⟩
  neg_mem' := fun ⟨_,hx,h⟩ => ⟨_, neg_mem hx, h.neg⟩
  mul_mem' := fun ⟨_, hx,h⟩ ⟨_, hy,g⟩ => ⟨_, mul_mem hx hy, h.mul g⟩
  inv_mem' := by
    rintro a ⟨_,hx,h⟩
    by_cases ha : a = 0
    · rw [ha, inv_zero]
      exact ⟨0, zero_mem _, (place v).zero⟩
    exact ⟨_, inv_mem hx, h.inv ha⟩

lemma mem_res : a ∈ res v K ↔ ∃ x ∈ K, Reduces v x a := Iff.rfl

lemma res_mono (v : Valuation Ω Γ) : Monotone (res v) := by
  rintro K L h a ⟨x,hx,e⟩
  exact ⟨x,h hx,e⟩
lemma independent_of_reduces {ι : Type} {f : ι → Ω} {g : ι → k v}
    (h : ∀ i, Reduces v (f i) (g i))
    (hg : LinearIndependent (res v K) g) :
    LinearIndependent K f := by
  rw [linearIndependent_iff'']
  intro s w hw he i
  by_contra hi
  have hi' : i ∈ s := by_contra fun hh => hi (hw i hh)
  obtain ⟨j,hj,m⟩ := Finset.exists_max_image s (fun i => v (w i)) ⟨i,hi'⟩
  have hp : 0 < v (w j) :=
    lt_of_lt_of_le (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr (by simpa))) (m i hi')
  let c k := (w k : Ω) / w j
  have hc k : v (c k) ≤ 1 := by
    rw [show c k = _ / _ from rfl, v.map_div, div_le_iff₀ hp, one_mul]
    by_cases hk : k ∈ s
    · exact m k hk
    simp [hw k hk]
  choose d hd using fun k => reduces (hc k)
  have mem k : d k ∈ res v K :=
    ⟨_, K.div_mem (w k).property (w j).property, hd k⟩
  change ∑ i ∈ s, (w i : Ω) * f i = 0 at he
  have hz : ∑ i ∈ s, c i * f i = 0 := by
    simp_rw [c, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, he, zero_mul]
  have hz' := reduces_sum (s := s) (fun k _ => (hd k).mul (h k))
  rw [hz] at hz'
  have e := linearIndependent_iff'.mp hg s (fun k => ⟨_,mem k⟩)
    (hz'.unique (place v).zero) j hj
  have hn : d j ≠ 0 := by
    rw [reduces_ne (hd j)]
    simp [c, v.map_div, hp.ne']
  exact hn (congrArg Subtype.val e)

lemma finite_res (h : K ≤ L) [FiniteDimensional K (extFld h)] :
    FiniteDimensional (res v K) (extFld (res_mono v h)) := by
  let E := extFld (res_mono v h)
  let B := Module.Free.chooseBasis (res v K) E
  choose f hf hr using fun i => mem_res.mp (B i).property
  let F := extFld h
  have hlin : LinearIndependent K (fun i => (⟨f i,hf i⟩:F)) := by
    apply LinearIndependent.of_comp F.val.toLinearMap
    exact independent_of_reduces hr
      (B.linearIndependent.map' E.val.toLinearMap (LinearMap.ker_eq_bot.mpr E.val.injective))
  have := hlin.finite
  exact Module.Finite.of_basis B
abbrev intRing (v : Valuation Ω Γ) (K : Subfield Ω) :=
  (v.comap K.subtype).valuationSubring

def redHom (v : Valuation Ω Γ) (K : Subfield Ω) :
    intRing v K →+* res v K :=
  let i : intRing v K →+* O v :=
    (K.subtype.comp (algebraMap _ K)).codRestrict (O v) fun z => z.property
  ((residue _).comp i).codRestrict _ fun z =>
    mem_res.mpr ⟨_, z.val.property, reduces_iff.mpr ⟨z.property,rfl⟩⟩

lemma redHom_surj : Function.Surjective (redHom v K) := by
  intro a
  obtain ⟨x,hx,h⟩ := mem_res.mp a.property
  obtain ⟨hx',e⟩ := reduces_iff.mp h
  exact ⟨⟨⟨x,hx⟩,hx'⟩,Subtype.ext e⟩

instance [IsAlgClosed K] : IsAlgClosed (res v K) := by
  refine IsAlgClosed.of_exists_root _ (fun p hm hi => ?_)
  have hp : p ∈ lifts (redHom v K) := Polynomial.map_surjective _ redHom_surj p
  obtain ⟨q,e,hd,hq⟩ := lifts_and_degree_eq_and_monic hp hm
  have hinj := IsFractionRing.injective (intRing v K) K
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective K hinj q
    (hd.symm ▸ hi.degree_pos.ne')
  have hi' : IsIntegral (intRing v K) a := ⟨q,hq,ha⟩
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, map_eq_zero_iff _ hinj] at ha
  exact ⟨redHom v K x, by rw [← e, eval_map_apply, ha, map_zero]⟩

lemma reduces_eval (p : (intRing v K)[X]) (hx : Reduces v x a) :
    Reduces v (aeval x (p.map (algebraMap _ K))) (aeval a (p.map (redHom v K))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n c =>
    rw [map_monomial, map_monomial, aeval_monomial, aeval_monomial]
    exact Place.Maps.mul (reduces_iff.mpr ⟨c.property,rfl⟩) (hx.pow n)
lemma integralCoeffs_map (p : (intRing v K)[X]) :
    IntegralCoeffs v (p.map (algebraMap _ K)) := by
  intro n
  rw [coeff_map]
  exact (p.coeff n).property

lemma exists_simple (hx : Reduces v x a) (ha : IsSeparable (res v K) a) :
    ∃ p : K[X], IntegralCoeffs v p ∧ v (aeval x p) < 1 ∧ v (aeval x (derivative p)) = 1 := by
  obtain ⟨q,hq⟩ := Polynomial.map_surjective (redHom v K) redHom_surj
    (minpoly (res v K) a)
  refine ⟨_, integralCoeffs_map q, ?_, ?_⟩
  · have h := reduces_eval q hx
    rw [hq, minpoly.aeval] at h
    exact reduces_zero.mp h
  rw [derivative_map]
  apply (reduces_ne (reduces_eval (derivative q) hx)).mp
  rw [← derivative_map, hq]
  exact Polynomial.Separable.aeval_derivative_ne_zero ha (minpoly.aeval _ _)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H
