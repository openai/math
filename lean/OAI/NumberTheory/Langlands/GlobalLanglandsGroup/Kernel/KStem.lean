module

public import OAI.NumberTheory.Langlands.URep.Class.Terms
public import OAI.NumberTheory.Langlands.UOpsInduction
public import OAI.NumberTheory.Langlands.UOpsCharacter
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import OAI.NumberTheory.Langlands.UOpsOps
import Mathlib.Tactic.Linarith

/-!
# Constituents (kernel argument)

Elementary bookkeeping for constituents, characters and twists of unitary
representations used in the proof of loc:kernel.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open URep URep.Class

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {x y z : Class G}

/-- A summand. -/
def Part (x y : Class G) : Prop := ∃ z, y = x + z

lemma Part.refl (x : Class G) : Part x x := ⟨0, (add_zero _).symm⟩
lemma Part.trans : Part x y → Part y z → Part x z := by
  rintro ⟨t, rfl⟩ ⟨u, rfl⟩
  exact ⟨_, add_assoc ..⟩

lemma Part.left (x y : Class G) : Part x (x + y) := ⟨y, rfl⟩
lemma Part.right (x y : Class G) : Part y (x + y) := ⟨x, add_comm ..⟩

lemma Part.comp (f : H →ₜ* G) : Part x y → Part (x.comp f) (y.comp f) := by
  rintro ⟨t, rfl⟩; exact ⟨_, comp_add x t f⟩

lemma Part.dim_le : Part x y → x.dim ≤ y.dim := by
  rintro ⟨t, rfl⟩; rw [dim_add]; omega

lemma Part.eq : Part x y → y.dim ≤ x.dim → x = y := by
  rintro ⟨t, rfl⟩ h
  rw [dim_add] at h
  rw [(dim_eq_zero t).mp (by omega), add_zero]

lemma terms_part {u : UDual G} (hu : u ∈ x.terms) : Part u.val x := by
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hu
  rw [← total_terms x, ht, total_cons]
  exact Part.left ..

lemma part_terms {u : UDual G} : Part u.val x → u ∈ x.terms := by
  rintro ⟨t, rfl⟩
  rw [terms_add, terms_val]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))

lemma part_iff (hx : x.Simple) : Part x y ↔ 0 < x.homDim y :=
  let u : UDual G := ⟨x, hx⟩
  (show Part u.val y ↔ u ∈ y.terms from ⟨part_terms, terms_part⟩).trans (mem_terms ..)

lemma finite_part (x : Class G) : {y : Class G | y.Simple ∧ Part y x}.Finite := by
  classical
  apply (x.terms.toFinset.finite_toSet.image UDual.val).subset
  rintro y ⟨hy, hp⟩
  exact ⟨⟨y, hy⟩, Multiset.mem_toFinset.mpr (part_terms hp), rfl⟩

lemma end_simple (hx : x.Simple) : x.homDim x = 1 := by
  classical
  rw [homDim_eq_of_simple x x hx hx, ite_eq_left rfl]

lemma find_hom (h : 0 < x.homDim y) : ∃ z : Class G, z.Simple ∧ Part z x ∧ Part z y := by
  induction x using Class.induction with
  | zero => simp at h
  | step u x ih =>
    rw [homDim_add_left] at h
    rcases Nat.add_pos_iff_pos_or_pos.mp h with h | h
    · exact ⟨u.val, u.simple, Part.left .., (part_iff u.simple).mpr h⟩
    · obtain ⟨z, hz, hp, hq⟩ := ih h
      exact ⟨z, hz, hp.trans (Part.right ..), hq⟩

lemma find_part (h : 0 < x.dim) : ∃ z : Class G, z.Simple ∧ Part z x := by
  induction x using Class.induction with
  | zero => simp at h
  | step u y _ => exact ⟨u.val, u.simple, Part.left ..⟩

lemma simple_terms (hx : x.Simple) : x.terms.card = 1 := by
  let u : UDual G := ⟨x, hx⟩
  change u.val.terms.card = _
  rw [terms_val, Multiset.card_singleton]

lemma simple_of_terms (h : x.terms.card = 1) : x.Simple := by
  obtain ⟨u, hu⟩ := Multiset.card_eq_one.mp h
  rw [← total_terms x, hu, total_singleton]
  exact u.simple

lemma terms_end (x : Class G) : x.terms.card ≤ x.homDim x := by
  induction x using Class.induction with
  | zero => simp
  | step u x ih =>
    rw [terms_add, Multiset.card_add, simple_terms u.simple, homDim_add_left, homDim_add_right,
      end_simple u.simple, homDim_add_right]
    omega

lemma terms_dim (x : Class G) : x.terms.card ≤ x.dim := by
  induction x using Class.induction with
  | zero => simp
  | step u x ih =>
    rw [terms_add, Multiset.card_add, simple_terms u.simple, dim_add]
    exact Nat.add_le_add (dim_pos_of_simple u.simple) ih

lemma terms_pos (hx : 0 < x.dim) : 0 < x.terms.card := by
  induction x using Class.induction with
  | zero => simp at hx
  | step u x _ =>
    rw [terms_add, Multiset.card_add, simple_terms u.simple]
    omega

lemma simple_of_end (h : x.homDim x = 1) : x.Simple := by
  apply simple_of_terms
  by_cases hx : 0 < x.dim
  · exact le_antisymm ((terms_end x).trans h.le) (terms_pos hx)
  rw [(dim_eq_zero x).mp (by omega), homDim_zero_left] at h
  omega

lemma terms_comp (f : H →ₜ* G) (x : Class G) :
    x.terms.card ≤ (x.comp f).terms.card := by
  induction x using Class.induction with
  | zero => simp
  | step u x ih =>
    rw [terms_add, comp_add, terms_add, Multiset.card_add, simple_terms u.simple, Multiset.card_add]
    exact Nat.add_le_add (terms_pos (by rw [dim_comp]; exact dim_pos_of_simple u.simple)) ih

lemma persists (f : H →ₜ* G) (h : (x.comp f).terms.card ≤ x.terms.card)
    (hy : y.Simple) (hp : Part y x) : (y.comp f).Simple := by
  obtain ⟨z,rfl⟩ := hp
  rw [terms_add, comp_add, terms_add, Multiset.card_add, Multiset.card_add] at h
  apply simple_of_terms
  have := terms_comp f y
  have := terms_comp f z
  have := simple_terms hy
  omega

lemma find_comp (f : H →ₜ* G) {t : Class H} (ht : t.Simple) (hp : Part t (x.comp f)) :
    ∃ y : Class G, y.Simple ∧ Part y x ∧ Part t (y.comp f) := by
  rw [part_iff ht] at hp
  induction x using Class.induction with
  | zero => simp at hp
  | step u y ih =>
    rw [comp_add, homDim_add_right] at hp
    rcases Nat.add_pos_iff_pos_or_pos.mp hp with h | h
    · exact ⟨u.val, u.simple, Part.left .., (part_iff ht).mpr h⟩
    · obtain ⟨z, hs, h1, h2⟩ := ih h
      exact ⟨z, hs, h1.trans (Part.right ..), h2⟩

lemma eq_simple (hx : x.Simple) (hy : y.Simple) (hp : Part x y) : x = y := by
  classical
  rw [part_iff hx, homDim_eq_of_simple _ _ hx hy] at hp
  split_ifs at hp with h
  · exact h
  · omega

def ad (x : Class G) : Class G := x.dual * x

lemma ad_comp (f : H →ₜ* G) : (ad x).comp f = ad (x.comp f) := by
  rw [ad, comp_mul, comp_dual]; rfl

lemma ad_hom (x y : Class G) : y.homDim (ad x) = (y * x).homDim x := by
  rw [ad, homDim_mul_right, dual_dual]

lemma ad_one (x : Class G) : (1 : Class G).homDim (ad x) = x.homDim x := by
  rw [ad_hom, one_mul]

lemma one_ad (hx : x.Simple) : Part 1 (ad x) := by
  rw [part_iff simple_one, ad_one, end_simple hx]
  exact Nat.zero_lt_one

lemma line_dual (hy : y.dim = 1) : y.dual * y = 1 :=
  (Part.eq (one_ad (simple_of_dim_one hy)) (by simp [ad, hy])).symm

lemma twist_ad (hy : y.dim = 1) : ad (y * x) = ad x := by
  rw [ad, dual_mul, mul_mul_mul_comm, line_dual hy, one_mul]
  rfl

lemma twist_simple (hx : x.Simple) (hy : y.dim = 1) : (y * x).Simple := by
  apply simple_of_end
  rw [← ad_one, twist_ad hy, ad_one, end_simple hx]

lemma self_iff (hx : x.Simple) (hy : y.dim = 1) : y * x = x ↔ Part y (ad x) := by
  classical
  rw [part_iff (simple_of_dim_one hy), ad_hom,
    homDim_eq_of_simple _ _ (twist_simple hx hy) hx]
  split_ifs with h <;> simp [h]

lemma torsion (hx : x.Simple) (hy : y.dim = 1) (hp : Part y (ad x)) :
    ∃ n : ℕ, 0 < n ∧ y ^ n = 1 := by
  have eq := (self_iff hx hy).mpr hp
  let S := {z : Class G | z.Simple ∧ Part z (ad x)}
  have hm (n : ℕ) : y ^ n ∈ S := by
    have hd : (y ^ n).dim = 1 := by simp [hy]
    refine ⟨simple_of_dim_one hd, (self_iff hx hd).mp ?_⟩
    clear hd
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, eq, ih]
  let f (n : ℕ) : S := ⟨_, hm n⟩
  have : Finite S := (finite_part (ad x)).to_subtype
  have hn : ¬ Function.Injective f := fun h =>
    (inferInstance : Infinite ℕ).not_finite (Finite.of_injective f h)
  obtain ⟨n,m,e,ne⟩ := Function.not_injective_iff.mp hn
  wlog h : n < m generalizing n m
  · exact this m n e.symm ne.symm (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
  refine ⟨k, by omega, ?_⟩
  have he : y ^ n = y ^ (n+k) := congrArg Subtype.val e
  rw [pow_add] at he
  have he' := congrArg ((y ^ n).dual * ·) he
  rw [← mul_assoc, line_dual (by simp [hy]), one_mul] at he'
  exact he'.symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
