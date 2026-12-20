module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Faces
public import OAI.NumberTheory.RankCircuits.XL.Seed.Trio
public import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

lemma tri_eq (x : F3) : tri x = ω x := by
  rcases signs x with rfl|rfl|rfl
  · have a : tri 0 = 0 := tri.map_nonunit (by simp)
    have b : ω 0 = 0 := ω.map_nonunit (by simp)
    exact a.trans b.symm
  · exact tri.map_one.trans ω.map_one.symm
  · exact tri_neg_one.trans ω_neg.symm

/-- The index-two subgroup. -/
def inside : Subgroup GQ := (cycl₁ trio).ker

instance : inside.Normal := by unfold inside; infer_instance

lemma inside_open : IsOpen (inside : Set GQ) :=
  (isOpen_discrete ({1} : Set (ZMod trio)ˣ)).preimage (continuous_cycl₁ trio)

variable {g h : GQ}

lemma mem_inside : g ∈ inside ↔ (cycl₁ trio g : ZMod trio) = 1 :=
  (Units.ext_iff).trans (by simp)

lemma cycl_out (hg : g ∉ inside) : (cycl₁ trio g : ZMod trio) = -1 :=
  (tiny_units _ (Units.ne_zero _)).resolve_left (mt mem_inside.mpr hg)

lemma conj_out : conjInf ∉ inside := by rw [mem_inside, cycl₁_conjInf]; decide

lemma inside_pair (hg : g ∉ inside) (hh : h ∉ inside) : g*h ∈ inside := by
  rw [mem_inside, map_mul, Units.val_mul, cycl_out hg, cycl_out hh, neg_mul_neg, one_mul]

lemma inside_square (g : GQ) : g^2 ∈ inside := by
  by_cases h : g ∈ inside
  · exact inside.pow_mem h _
  rw [pow_two]; exact inside_pair h h

def sign : GQ →* ℂ where
  toFun g := ω ↑(cycl₁ trio g)
  map_one' := by simp
  map_mul' := by intros; simp

lemma sign_eq (g) : sign g = ω ↑(cycl₁ trio g) := rfl

lemma sign_in (hg : g ∈ inside) : sign g = 1 := by rw [sign_eq, mem_inside.mp hg,map_one]
lemma sign_out (hg : g ∉ inside) : sign g = -1 := by rw [sign_eq, cycl_out hg, ω_neg]
lemma sign_frob {q : Primes} (hne : q ≠ trio) :
    sign (loc q (frob q)) = ω q := by rw [sign_eq, cycl₁_frob hne.symm]
lemma sign_sq (g : GQ) : sign g ^ 2 = 1 := by rw [← map_pow, sign_in (inside_square g)]

lemma sign_inv (g : GQ) : sign g⁻¹ = sign g := by
  by_cases h : g ∈ inside
  · rw [sign_in (inside.inv_mem h), sign_in h]
  · rw [sign_out (mt inside.inv_mem_iff.mp h), sign_out h]

end OAI.NumberTheory.RankCircuits.LT.Outer
