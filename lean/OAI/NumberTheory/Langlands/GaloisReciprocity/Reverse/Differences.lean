module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Heart
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Difference lemma

Suppose f integral over B has all first differences R_g f - f in B. We prove f ∈ B,
by comparing its minimal polynomial with its translates. Since B may have zero divisors,
we have to explain why it makes sense to speak of THE minimal polynomial.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

open Polynomial

private theorem second {R : Type*} [CommRing R] {p : R[X]} {d : ℕ}
    (h : p.Monic) (e : p.natDegree = d + 1) (r : R) :
    (taylor r p).coeff d = (d + 1 : R) * r + p.coeff d := by
  have : (hasseDeriv d p).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le p d).trans (by rw [e]; omega)
  rw [taylor_coeff, eq_X_add_C_of_natDegree_le_one this, eval_add, eval_mul,
    eval_C, eval_C, eval_X, hasseDeriv_coeff, hasseDeriv_coeff, add_comm 1 d]
  have hp : p.coeff (d + 1) = 1 := e ▸ h.coeff_natDegree
  simp [hp]

variable {K G : Type} [Field K] [Group G]
  [TopologicalSpace K] [TopologicalSpace G]
  [IsTopologicalRing K] [CharZero K]

local notation "B" => heart K G

private theorem shift_injective (g : G) : Function.Injective (shift (K := K) g) := by
  intro a b e
  refine Subtype.ext (funext fun x => ?_)
  have : a.val (x * g⁻¹ * g) = b.val (x * g⁻¹ * g) :=
    congrArg (fun y : B => y.val (x * g⁻¹)) e
  rwa [inv_mul_cancel_right] at this

private theorem shift_eval (f : G → K) (p : Polynomial B) (g : G) :
    aeval (rightTranslate g f) (p.map (shift g)) = rightTranslate g (aeval f p) := by
  let φ : (G → K) →+* (G → K) :=
    { (rightTranslate g).toAddMonoidHom with map_one' := rfl, map_mul' := fun _ _ => rfl }
  rw [aeval_def, eval₂_map, aeval_def]
  exact (hom_eval₂ p (algebraMap _ _) φ f).symm

theorem integral_shift {f : G → K} (hi : IsIntegral B f) (g : G) :
    IsIntegral B (rightTranslate g f) := by
  obtain ⟨p, m, hp⟩ := hi
  refine ⟨p.map (shift g), m.map _, ?_⟩
  rw [← aeval_def, shift_eval, aeval_def, hp, map_zero]

variable {f : G → K} (hd : ∀ g, rightTranslate g f - f ∈ heart K G)

private def diff (g : G) : B := ⟨_, hd g⟩

private theorem shift_zero {p : Polynomial B} (hp : aeval f p = 0) (g : G) :
    aeval f (taylor (diff hd g) (p.map (shift g))) = 0 := by
  have e : f + algebraMap B (G → K) (diff hd g) = rightTranslate g f :=
    add_sub_cancel _ _
  rw [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, e, shift_eval, hp, map_zero]

variable [IsTopologicalGroup G]
include hd

private theorem minimal (hi : IsIntegral B f) :
    ∃ p : Polynomial B, p.Monic ∧ aeval f p = 0 ∧
      ∀ q : Polynomial B, q ≠ 0 → aeval f q = 0 → p.degree ≤ q.degree := by
  obtain ⟨p, m, hp⟩ := hi
  -- Minimize over ALL nonzero relations, not necessarily monic.
  obtain ⟨q, ⟨nz, hq⟩, hmin⟩ := (InvImage.wf degree wellFounded_lt).has_min
    {q : Polynomial B | q ≠ 0 ∧ aeval f q = 0} ⟨p, m.ne_zero, hp⟩
  let I := RingHom.ker (aeval (R := (↥B)) f)
  have one : 1 ∈ I.leadingCoeffNth q.natDegree := by
    apply saturation _ _ _ (leadingCoeff_ne_zero.mpr nz)
    · intro x hx g
      rw [Ideal.mem_leadingCoeffNth] at hx ⊢
      obtain ⟨u, hu, le, rfl⟩ := hx
      refine ⟨_, show aeval f _ = 0 from shift_zero hd (p := u) hu g, ?_, ?_⟩
      · rwa [degree_taylor, degree_map_eq_of_injective (shift_injective g)]
      · rw [leadingCoeff_taylor, leadingCoeff_map_of_injective (shift_injective g)]
    · exact (I.mem_leadingCoeffNth ..).mpr ⟨q, hq, degree_le_natDegree, rfl⟩
  rw [Ideal.mem_leadingCoeffNth, ← degree_eq_natDegree nz] at one
  obtain ⟨t, ht, le, lc⟩ := one
  exact ⟨t, lc, ht, fun _ nz h => le.trans (le_of_not_gt (hmin _ ⟨nz, h⟩))⟩

/-- Difference lemma. -/
theorem differences (hi : IsIntegral B f) : f ∈ B := by
  obtain ⟨p, m, hp, min⟩ := minimal hd hi
  have pos : 0 < p.natDegree := m.natDegree_pos.mpr (by
    rintro e; rw [e, map_one] at hp; exact one_ne_zero hp)
  obtain ⟨d, nd⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let b := p.coeff d
  have eq (g : G) : (d + 1 : B) * diff hd g + shift g b = b := by
    let q := taylor (diff hd g) (p.map (shift g))
    have deg : q.degree = p.degree := by
      rw [degree_taylor, degree_map_eq_of_injective (shift_injective g)]
    have lc : q.leadingCoeff = p.leadingCoeff := by
      rw [leadingCoeff_taylor, leadingCoeff_map_of_injective (shift_injective g),
        m.leadingCoeff, map_one]
    have unique : p = q := by
      by_contra h
      apply not_le.mpr (degree_sub_lt_left deg.symm m.ne_zero lc.symm)
      apply min _ (sub_ne_zero.mpr h)
      rw [map_sub, hp, shift_zero hd hp, sub_self]
    have e : q.coeff d = b := by rw [← unique]
    rwa [second (m.map _) (d := d) (by rw [m.natDegree_map, nd]), coeff_map] at e
  let n := (d + 1 : K)
  have nz : n ≠ 0 := by simpa [n] using (Nat.cast_ne_zero (R := K)).mpr (Nat.succ_ne_zero d)
  let z := n * f 1 + b.val 1
  suffices n • f + b.val = algebraMap K (G → K) z by
    apply (B).toSubmodule.smul_mem_iff nz |>.mp
    rw [← add_sub_cancel_right (n • f) b.val, this]
    exact (B).sub_mem ((B).algebraMap_mem _) b.property
  funext g
  let ev := (Pi.evalRingHom (fun _ : G => K) 1).comp (B).val.toRingHom
  have e := congrArg ev (eq g)
  rw [map_add, map_mul, map_add, map_one, map_natCast] at e
  change n * (f (1 * g) - f 1) + b.val (1 * g) = b.val 1 at e
  rw [one_mul, mul_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add'] at e
  exact e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
