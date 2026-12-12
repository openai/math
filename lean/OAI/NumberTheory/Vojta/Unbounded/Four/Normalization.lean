module

public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Orders
import OAI.NumberTheory.Transcendence.Deep.RZ.Place

/-!
# Extending across normalization

We use place extension in the Riemann–Zariski form
(`Transcendence.RZ.Place.exists_maps_of_injective`),
then the specific structure of places on a curve function field.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {F : Type} [Field F] [Algebra K F]

open OAI.NumberTheory.Transcendence

private theorem inverse_not_mem (p : RZ.Place F K)
    (h : ∀ a, p.Maps (algebraMap K F a) a)
    {x : F} {b : K} (hx : p.Maps x b) (hne : x - algebraMap K F b ≠ 0) :
    (x - algebraMap K F b)⁻¹ ∉ p.dom := by
  rintro ⟨y, hy⟩
  have h₁ := (hx.sub (h b)).mul hy
  rw [mul_inv_cancel₀ hne, sub_self, zero_mul] at h₁
  exact zero_ne_one (h₁.unique p.one)

/-- For any subalgebra of the function field, a K-point extends to a place. -/
public theorem exists_extends [IsCurve F] [PlaceTheory] {A : Type*} [CommRing A] [Algebra K A]
    (i : A →ₐ[K] F) (hi : Function.Injective i) (f : A →ₐ[K] K) :
    ∃ P : Place F, ∀ x, P.Reg (i x) ∧ P.res (i x) = f x := by
  obtain ⟨p, hp⟩ := RZ.Place.exists_maps_of_injective i.toRingHom f.toRingHom hi
  change ∀ x, p.Maps (i x) (f x) at hp
  have h (a) : p.Maps (algebraMap K F a) a := by
    simpa using hp (algebraMap K A a)
  have hproper : p.dom ≠ ⊤ := by
    intro e
    obtain ⟨t, ht, -⟩ := IsCurve.exists_nonconstant_finite (F := F)
    have ht' := p.maps_eval (x := t) (by rw [e]; trivial)
    exact inverse_not_mem p h ht' (sub_ne_zero.mpr fun h => ht ⟨_, h.symm⟩)
      (by rw [e]; trivial)
  obtain ⟨P, hP⟩ := place_of_not_top p.dom hproper (fun a => (h a).mem)
  refine ⟨P, fun x => ⟨(hP _).mpr (hp x).mem, P.res_eq_of_van_sub ?_⟩⟩
  apply or_iff_not_imp_left.mpr
  intro hne
  rw [← not_le, ← P.reg_inv_iff, hP]
  exact inverse_not_mem p h (hp x) hne

end OAI.NumberTheory.Vojta.Unbounded.Four
