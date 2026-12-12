module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Group lemmas for Brauer induction

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer

variable {G : Type} [Group G]


open scoped IsMulCommutative in
lemma nil_of_comm [IsMulCommutative G] : Group.IsNilpotent G :=
  inferInstanceAs (Group.IsNilpotent G)

lemma nil_sup_center (H : Subgroup G) [Group.IsNilpotent H] :
    Group.IsNilpotent ↥(H ⊔ Subgroup.center G) := by
  let Z := Subgroup.center G
  have : Group.IsNilpotent Z := nil_of_comm
  let f : H × Z →* ↥(H ⊔ Z) := {
    toFun := fun x => ⟨x.1.val * x.2.val, Subgroup.mem_sup_of_normal_right.mpr
      ⟨_,x.1.prop,_,x.2.prop,rfl⟩⟩
    map_one' := Subtype.ext (one_mul _)
    map_mul' := fun x y => Subtype.ext (by
      change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
        (x.1.val * x.2.val) * (y.1.val * y.2.val)
      rw [mul_assoc, ← mul_assoc y.1.val, Subgroup.mem_center_iff.mp x.2.prop y.1.val,
        mul_assoc, mul_assoc]) }
  apply Group.nilpotent_of_surjective f
  intro x
  obtain ⟨y,hy,z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp x.prop
  exact ⟨(⟨y,hy⟩,⟨z,hz⟩),Subtype.ext e⟩

variable [Finite G]

/-- High p-power projection. -/
lemma exists_projection (p : ℕ) :
    ∃ k : ℕ, (∀ g : G, (g ^ (p^k)) ^ (p^k) = g ^ (p^k)) ∧
      (∀ g : G, (∃ i : ℕ, g ^ (p^i) = 1) → g ^ (p^k) = 1) := by
  let f (i : ℕ) (g : G) := g ^ (p ^ (2 ^ i))
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,h,h'⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact h.lt_or_gt.elim (fun e => ⟨_,_,e,h'⟩) (fun e => ⟨_,_,e,h'.symm⟩)
  have hij' : 2^i * 2 ≤ (2 : ℕ)^j := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hij
  let k := 2^j - 2^i
  have hk : 0 < k := by have := Nat.lt_two_pow_self (n := i); omega
  have hs (g : G) : (g ^ (p^k)) ^ (p^k) = g ^ (p^k) := by
    rw [← pow_mul, ← pow_add]
    let t := k - 2^i
    have e1 : k+k = 2^j + t := by omega
    have e2 : k = 2^i + t := by omega
    rw [e1, e2, pow_add, pow_add, pow_mul, pow_mul]
    exact congrArg (· ^ (p ^ t)) (congrFun he.symm g)
  refine ⟨k,hs,?_⟩
  rintro g ⟨n,hn⟩
  induction n generalizing g with
  | zero =>
    rw [pow_zero, pow_one] at hn
    rw [hn, one_pow]
  | succ n ih =>
    rw [← hs]
    apply ih
    rw [← pow_mul, ← pow_add, show k+n = n.succ + (k-1) by omega, pow_add, pow_mul, hn, one_pow]

set_option maxHeartbeats 1000000 in
lemma sylow_fixed_count {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    {g : G} {n : ℕ} (h : g ^ (p^n) = 1) :
    ¬p ∣ Nat.card {t : G ⧸ (P : Subgroup G) // g • t = t} := by
  classical
  let X := G ⧸ (P : Subgroup G)
  let := Fintype.ofFinite X
  let f := MulAction.toEndHom (M := G) (α := X)
  have hf : f g ^ (p ^ n) = 1 := by rw [← map_pow, h, map_one]
  have hm : Nat.card X ≡ Nat.card (Function.fixedPoints (f g)) [MOD p] := by
    simpa only [← Nat.card_eq_fintype_card] using
      Equiv.Perm.card_fixedPoints_modEq (f := f g) (p := p) (n := n) hf
  exact fun hd => P.not_dvd_index (Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))

end Artin.Brauer

end OAI.NumberTheory.Transcendence
