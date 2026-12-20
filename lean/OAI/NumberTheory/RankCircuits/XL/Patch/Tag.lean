module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Wash
public import Mathlib.Algebra.Order.Group.PiLex

/-! Ordering monomials by mass, then color. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {α β : Type} (t : Tone α β)

abbrev Tag (β : Type) := ℕ ×ₗ Lex (β → ℤ)

def Tone.tag (l : Line α) : Tag β := toLex (t.mass l, toLex (t.tail l))

namespace Tag

def mass (r : Tag β) : ℕ := (ofLex r).1
def tail (r : Tag β) : β → ℤ := ofLex (ofLex r).2

theorem ext {r s : Tag β} (hm : r.mass = s.mass) (ht : r.tail = s.tail) :
    r = s := ofLex.injective (Prod.ext hm (ofLex.injective ht))

theorem lt_of_mass_lt [LinearOrder β] {r s : Tag β} (h : r.mass < s.mass) : r < s :=
  Prod.Lex.left _ _ h

end Tag

namespace Tone

@[simp] theorem tag_mass (l) : (t.tag l).mass = t.mass l := rfl
@[simp] theorem tag_tail (l) : (t.tag l).tail = t.tail l := rfl

theorem tag_append (l m) : t.tag (l ++ m) = t.tag l + t.tag m := by
  rw [tag, Weight.mass_append, tail_append]; rfl

theorem tag_lt_of_mass_lt [LinearOrder β] {l m} (h : t.mass l < t.mass m) :
    t.tag l < t.tag m := Tag.lt_of_mass_lt h

theorem tag_cons_gt [LinearOrder β] (i l) :
    t.tag l < t.tag (i :: l) :=
  t.tag_lt_of_mass_lt (by rw [Weight.mass_cons]; exact Nat.lt_add_of_pos_left (t.weight_pos i))

theorem tag_append_lt [Finite β] [LinearOrder β] {l m} (h : t.tag l < t.tag m) (k) :
    t.tag (l ++ k) < t.tag (m ++ k) := by
  simp only [tag, Prod.Lex.toLex_lt_toLex] at *
  simp only [Weight.mass_append, tail_append, add_lt_add_iff_right, add_left_inj,
    toLex_add]
  exact h

section
variable [Finite α] [Finite β]

theorem exists_bound :
    ∃ C, (∀ i, t.weight i ≤ C) ∧ (∀ i j, (t.paint i j).natAbs ≤ C) := by
  obtain ⟨a, ha⟩ := (Set.finite_range t.toWeight.weight).bddAbove
  obtain ⟨b, hb⟩ := (Set.finite_range (fun x : Option α × β => (t.paint x.1 x.2).natAbs)).bddAbove
  exact ⟨a+b, fun i => (ha (Set.mem_range_self i)).trans (Nat.le_add_right ..),
    fun i j => (hb (Set.mem_range_self (i, j))).trans (Nat.le_add_left ..)⟩

def bound : ℕ := t.exists_bound.choose

theorem mass_le (l : Line α) : t.mass l ≤ l.length * t.bound := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [Weight.mass_cons, List.length_cons, add_mul, one_mul]
    exact (Nat.add_le_add (t.exists_bound.choose_spec.1 i) ih).trans (Nat.add_comm ..).le

theorem tail_le (l : Line α) (j : β) : (t.tail l j).natAbs ≤ t.mass l * t.bound := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (t.length_le_mass l))
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [tail_cons, Pi.add_apply, List.length_cons, add_mul, one_mul]
    exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add
      (t.exists_bound.choose_spec.2 i j) ih).trans (Nat.add_comm ..).le)
end

def low (U : ℕ) : Set (Tag β) := {r | r.mass < U ∧ r ∈ Set.range t.tag}

theorem low_mono : Monotone t.low :=
  fun _ _ h _ hx => ⟨hx.1.trans_le h, hx.2⟩

variable [Finite α] [Finite β]

private theorem box_est (U D : ℕ) (S : Set (Tag β))
    (h : ∀ r ∈ S, r ∈ t.low U ∧ U ≤ r.mass + D) :
    S.Finite ∧ S.ncard ≤ D * (2 * (U * t.bound) + 1)^Nat.card β := by
  let T := U * t.bound
  have hM (r : S) : U - (r.val.mass + 1) < D := by
    have h1 := (h _ r.property).1.1
    have h2 := (h _ r.property).2
    omega
  have hT (r : S) (j : β) : (r.val.tail j).natAbs ≤ T := by
    rcases r with ⟨r, hr⟩
    obtain ⟨hu, l, rfl⟩ := (h r hr).1
    exact (t.tail_le l j).trans (Nat.mul_le_mul_right _ hu.le)
  let f (r : S) : Fin D × (β → Fin (2*T+1)) :=
    (⟨_, hM r⟩, fun j => ⟨(r.val.tail j + T).toNat, by have := hT r j; omega⟩)

  have inj : Function.Injective f := by
    intro r s e
    refine Subtype.ext (Tag.ext ?_ (funext fun j => ?_))
    · have ee : U - (r.val.mass + 1) = U - (s.val.mass + 1) :=
        congrArg (fun x => x.1.val) e
      have hr := (h _ r.property).1.1
      have hs := (h _ s.property).1.1
      omega
    · have ee : (r.val.tail j + T).toNat = (s.val.tail j + T).toNat :=
        congrArg (fun x => (x.2 j).val) e
      have hr := hT r j
      have hs := hT s j
      omega
  refine ⟨Finite.of_injective f inj, ?_⟩
  simpa [Nat.card_prod, Nat.card_fun] using Nat.card_le_card_of_injective f inj

theorem low_finite (U : ℕ) : (t.low U).Finite :=
  (t.box_est U U _ fun _ hr => ⟨hr, Nat.le_add_left ..⟩).1

/-- Thin boundary: deleting all translates by one label of bounded mass loses
one order of growth in the number of labels. No convexity needed. -/
theorem boundary (U D : ℕ) (S : Set (Tag β)) (hS : S ⊆ t.low U)
    (l : Line α) (hl : t.mass l ≤ D)
    (hm : ∀ m, t.tag (l ++ m) ∉ S) :
    S.ncard ≤ D * (2 * (U * t.bound) + 1)^Nat.card β := by
  have inj : (t.low (U-D)).ncard ≤ (t.low U \ S).ncard := by
    refine Set.ncard_le_ncard_of_injOn (t.tag l + ·) ?_
      (fun _ _ _ _ => add_left_cancel) ((t.low_finite U).sdiff)
    rintro _ ⟨hu, m, rfl⟩
    rw [← tag_append]
    refine ⟨⟨?_, Set.mem_range_self _⟩, hm _⟩
    rw [tag_mass] at hu
    rw [tag_mass, Weight.mass_append]
    omega
  have hsdiff := (t.box_est U D (t.low U \ t.low (U-D)) (by
    rintro r ⟨hr, hn⟩
    refine ⟨hr, ?_⟩
    by_contra! hs
    exact hn ⟨by omega, hr.2⟩)).2
  rw [Set.ncard_sdiff (t.low_mono (Nat.sub_le ..)) (t.low_finite _)] at hsdiff
  rw [Set.ncard_sdiff hS ((t.low_finite _).subset hS)] at inj
  have := Set.ncard_le_ncard hS (t.low_finite _)
  omega

end Tone

end
end OAI.NumberTheory.RankCircuits.XL.Wash
