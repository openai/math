module

public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-!
# Finite lift via crossed transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

variable {F : Type*} [Group F] (T : Subgroup F) [T.Normal] [T.FiniteIndex]

local notation "Q" => F ⧸ T


lemma finite_patch (comm : ∀ a ∈ T, ∀ b ∈ T, a*b = b*a)
    (roots : ∀ (n : ℕ), 0 < n → ∀ x ∈ T, ∃ y ∈ T, y ^ n = x)
    (tors : ∀ (n : ℕ), 0 < n → {x | x ∈ T ∧ x ^ n = 1}.Finite) :
    ∃ A : Subgroup F, (A : Set F).Finite ∧ ∀ x, ∃ y ∈ A, x * y⁻¹ ∈ T := by
  let : CommGroup T := { (inferInstance : Group T) with
    mul_comm := fun a b => Subtype.ext (comm _ a.prop _ b.prop) }
  let : Fintype (Q) := Fintype.ofFinite _
  let q := QuotientGroup.mk' T
  let s := fun z : (Q) => z.out
  have qs (z) : q (s z) = z := QuotientGroup.out_eq' _
  have mem (x) : x ∈ T ↔ q x = 1 := (QuotientGroup.eq_one_iff _).symm
  let d (x : F) (z : (Q)) : T :=
    ⟨x * s z * (s (q x * z))⁻¹, by simp [mem, qs]⟩
  let c (x : F) := ∏ z, d x z
  let g (x : F) : MulAut T :=
    T.normalizerMonoidHom ⟨x, by rw [Subgroup.normalizer_eq_top]; trivial⟩
  have gv (x) (u : T) : (g x u : F) = x * u * x⁻¹ := rfl
  have mul (x y) : c (x*y) = g x (c y) * c x := by
    have e (z) : d (x*y) z = g x (d y z) * d x (q y * z) := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, gv]
      simp only [d, map_mul, mul_assoc]
      group
    simp only [c, e, Finset.prod_mul_distrib, map_prod]
    exact congrArg _ (Equiv.prod_comp (Equiv.mulLeft (q y)) (d x))
  let n := Fintype.card (Q)
  have hn : 0 < n := Fintype.card_pos
  have pow (u : T) : c u = u ^ n := by
    have e (z) : d u z = u := Subtype.ext (by simp [d, (mem _).mp u.prop])
    simp [c,e,n]
  have one : c 1 = 1 := by simpa using pow 1
  let A : Subgroup F := {
    carrier := {x | c x = 1}
    one_mem' := one
    mul_mem' := fun {x y} (hx : c x = 1) (hy : c y = 1) =>
      show c (x*y) = 1 by rw [mul, hx, hy, map_one, mul_one]
    inv_mem' := fun {x} (hx : c x = 1) => by
      simpa [hx, one] using (mul x⁻¹ x).symm }
  have lift (x) : ∃ y ∈ A, x * y⁻¹ ∈ T := by
    obtain ⟨t,ht,he⟩ := roots n hn _ (T.inv_mem (c x).prop)
    refine ⟨t*x, ?_, by simpa using T.inv_mem ht⟩
    have act : g t (c x) = c x := by
      apply Subtype.ext
      rw [gv,comm _ ht _ (c x).prop]
      group
    change c _ = 1
    rw [mul, act, show c t = (c x)⁻¹ from (pow ⟨t,ht⟩).trans (Subtype.ext he), mul_inv_cancel]
  refine ⟨A, ?_, lift⟩
  choose r hr he using fun z => lift (s z)
  apply ((tors n hn).image2 (· * ·) (Set.finite_range r)).subset
  intro x hx
  let z := q x
  let y := x * (r z)⁻¹
  have hy : y ∈ T := by
    have e := (mem _).mp (he z)
    rw [map_mul, qs] at e
    exact (mem _).mpr ((map_mul q _ _).trans e)
  have hcy : c y = 1 := A.mul_mem hx (A.inv_mem (hr z))
  refine ⟨y,⟨hy,?_⟩, _, ⟨z,rfl⟩, inv_mul_cancel_right _ _⟩
  exact congrArg Subtype.val ((pow ⟨y,hy⟩).symm.trans hcy)
