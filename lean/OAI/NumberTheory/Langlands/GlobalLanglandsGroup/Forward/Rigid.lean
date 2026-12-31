module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Axis
public import OAI.NumberTheory.Langlands.SatakeEq.DetMap

import OAI.NumberTheory.Langlands.SatakeEq.Insertion
import OAI.NumberTheory.Langlands.FRep.Equiv
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.InsertIso
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Rigidity of packets after extending the equations to all motions. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open SatakeEq Module

variable {G : Type*} [Group G] {n : ℕ} {X : FRep ℂ G}
  {R : FRep ℂ (Fin n → G)}

private def Eqn (X : FRep ℂ G) (R : FRep ℂ (Fin n → G)) (h : Times n → R) :=
  ∀ t s k, ∑ i, R.ρ (Pi.mulSingle i k) (h (t * Pi.mulSingle i s)) = X.char k • h t

section Model
variable {h : Times n → X.boxPower n}
local notation "ins" => slotEnd (k := ℂ) (fun _ : Fin n ↦ X)

private lemma extend (hx : X.Simple) (e : Eqn X (X.boxPower n) h)
    (t s) (A : End ℂ X) :
    ∑ i, ins i A (h (t * Pi.mulSingle i s)) = LinearMap.trace ℂ X A • h t := by
  have ha : A ∈ Submodule.span ℂ (Set.range X.ρ) := by rw [hx.span_range]; trivial
  induction ha using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨g,rfl⟩ := ha
    simpa only [FRep.boxPower, FRep.ρ_piBox_mulSingle] using! e t s g
  | zero => simp
  | add _ _ _ _ h h' =>
    simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib,h,h',add_smul]
  | smul _ _ _ h =>
    simp only [map_smul, LinearMap.smul_apply, ← Finset.smul_sum,h,smul_assoc]

private lemma model (hx : X.Simple) (d : X.dim = n) (e : Eqn X (X.boxPower n) h)
    (w : ⋀[ℂ]^n X) (hw : w ≠ 0) :
    ∃ c : ℂ, ∀ t, h t = c • epsilon X w := by
  have static t A : ∑ i, ins i A (h t) = LinearMap.trace ℂ X A • h t := by
    simpa using extend hx e t 1 A
  have shift t s (j : Fin n) : h (t * Pi.mulSingle j s) = h t := by
    let x i := h (t * Pi.mulSingle i s) - h t
    exact sub_eq_zero.mp (slot_family_zero d x (fun A ↦ by
      simp only [x,map_sub,Finset.sum_sub_distrib]
      rw [extend hx e t s A,static,sub_self]) j)
  obtain ⟨c,hc⟩ := alt_of_insert d _ (static 1) w hw
  refine ⟨c, fun t ↦ Eq.trans ?_ hc⟩
  rw [← Finset.univ_prod_mulSingle t]
  generalize (Finset.univ : Finset (Fin n)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ ne ih => rw [Finset.prod_insert ne,mul_comm,shift,ih]

end Model

private lemma via_iso (hx : X.Simple) (d : X.dim = n)
    {h : Times n → R} (e : Eqn X R h)
    (iso : R.Iso (X.boxPower n))
    (w : ⋀[ℂ]^n X) (hw : w ≠ 0) :
    ∃ L : X.boxPower n →ₗ[ℂ] R, ∀ t k,
      R.ρ k (h t) = L ((X.boxPower n).ρ k (epsilon X w)) := by
  obtain ⟨u⟩ := iso
  have eqq : Eqn X (X.boxPower n) (fun t ↦ u (h t)) := by
    intro t s k
    simp_rw [← FRep.Equiv.comm, ← map_sum, e t s k, map_smul]
  obtain ⟨c,hc⟩ := model hx d eqq w hw
  refine ⟨u.toLinearEquiv.symm.toLinearMap.comp (c • LinearMap.id), fun t k ↦ ?_⟩
  apply u.toLinearEquiv.injective
  change u _ = u.toLinearEquiv (u.toLinearEquiv.symm (c • _))
  rw [u.toLinearEquiv.apply_symm_apply, FRep.Equiv.comm, hc, map_smul]
  rfl

/-- Given the equations in a packet in irreducible compact slots, now
against tr X on every element, recover the packet from the determinant line. -/
theorem rigid (hx : X.Simple) (d : X.dim = n) {Y : Fin n → FRep ℂ G}
    (hy : ∀ i, (Y i).Simple) {h : Times n → FRep.piBox Y}
    (he : ∀ z : Multiplicative ℝ × G,
      ∑ i, act _ (Pi.mulSingle i z) h = X.char z.2 • h)
    (w : ⋀[ℂ]^n X) (hw : w ≠ 0) :
    ∃ L : X.boxPower n →ₗ[ℂ] FRep.piBox Y, ∀ t k,
      (FRep.piBox Y).ρ k (h t) = L ((X.boxPower n).ρ k (epsilon X w)) := by
  have e : Eqn X (FRep.piBox Y) h := by
    intro t s k
    simpa only [Finset.sum_apply, act_apply,tPart_mulSingle,kPart_mulSingle,
      Pi.smul_apply] using congr_fun (he (s,k)) t
  by_cases hv : ∀ t, h t = 0
  · exact ⟨0, by simp [hv]⟩
  obtain ⟨t,hne⟩ := not_forall.mp hv
  refine via_iso hx d e (FRep.iso_piBox
    (insert_iso hx hy (slotEnd (fun i ↦ Y i)) (h t) hne ?_)) w hw
  intro g
  simpa only [FRep.ρ_piBox_mulSingle, Pi.mulSingle_one, mul_one] using! e t 1 g

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
