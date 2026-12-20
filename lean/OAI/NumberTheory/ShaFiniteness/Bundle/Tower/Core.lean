module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Motion

/-! Directed towers of finite windows. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj

/-- A complete two-sided module with cofinal suffixes, and suffix quotients
("bars") in a Stage. -/
structure Tower {H : Stage} (M : H.Motion) where
  α : Type 1
  [group : AddCommGroup α]
  suf : ℝ → AddSubgroup α
  run : ℝ → α →+ α
  anti : Antitone suf
  cover (x) : ∃ a, x ∈ suf a
  sep (x) : (∀ a, x ∈ suf a) → x = 0
  complete (x : ℕ → α) : (∀ n : ℕ, x (n+1) - x n ∈ suf n) →
    ∃ y, ∀ n : ℕ, y - x n ∈ suf n
  run_zero (x) : run 0 x = x
  run_add (s t x) : run (s+t) x = run t (run s x)
  run_mem (s) {x a} : x ∈ suf a → run s x ∈ suf (a+s)

  bar : ℝ → ℝ → H.Obj
  see (a b) : suf a →+ bar a b
  surj (a b) : Function.Surjective (see a b)
  see_eq_zero {a b} (x : suf a) : see a b x = 0 ↔ x.val ∈ suf b


  trim_ex {a b c d} (ha : c ≤ a) (hb : d ≤ b) :
    ∃ f : bar a b ⟶ₒ bar c d, ∀ x : suf a,
      f (see a b x) = see c d ⟨x, anti ha x.property⟩
  slide_ex (s a b) :
    ∃ f, M.Semi s (bar a b) (bar (a+s) (b+s)) f ∧
      ∀ x : suf a, f (see a b x) = see _ _ ⟨_, run_mem s x.property⟩

attribute [instance] Tower.group

namespace Tower

variable {H : Stage} {M : H.Motion} (T : Tower M) {a b c d : ℝ}

instance : CoeSort (Tower M) (Type 1) := ⟨Tower.α⟩

def roll (s : ℝ) : T ≃+ T where
  __ := T.run s
  toFun := T.run s
  invFun := T.run (-s)
  left_inv x := by rw [← run_add, add_neg_cancel, run_zero]
  right_inv x := by rw [← run_add, neg_add_cancel, run_zero]

@[simp] theorem run_eq (s) (x : T) : T.run s x = T.roll s x := rfl

@[simp] theorem roll_zero (x : T) : T.roll 0 x = x := T.run_zero _
theorem roll_roll (s t) (x : T) : T.roll t (T.roll s x) = T.roll (s+t) x :=
  (T.run_add ..).symm

theorem roll_mem (s) {x : T} (h : x ∈ T.suf a) : T.roll s x ∈ T.suf (a+s) :=
  T.run_mem _ h


@[simp] theorem roll_mem_iff (s) {x : T} :
    T.roll s x ∈ T.suf (a+s) ↔ x ∈ T.suf a :=
  ⟨fun h => by simpa [roll_roll] using T.roll_mem (-s) h, T.roll_mem s⟩

def rank : ℝ := (T.bar 0 1).vol / M.unit
theorem rank_nonneg : 0 ≤ T.rank := div_nonneg (vol_nonneg _) M.pos.le

attribute [simp] see_eq_zero

theorem see_eq_see (x y : T.suf a) :
    T.see a b x = T.see a b y ↔ x.val - y.val ∈ T.suf b := by
  rw [← sub_eq_zero, ← map_sub, see_eq_zero]; rfl

def trim (ha : c ≤ a) (hb : d ≤ b) : T.bar a b ⟶ₒ T.bar c d :=
  (T.trim_ex ha hb).choose

@[simp] theorem trim_see (ha : c ≤ a) (hb : d ≤ b) (x : T.suf a) :
    T.trim ha hb (T.see a b x) = T.see c d ⟨x, T.anti ha x.property⟩ :=
  (T.trim_ex ha hb).choose_spec x

def slide (s a b) : T.bar a b → T.bar (a+s) (b+s) :=
  (T.slide_ex s a b).choose

theorem semi_slide (s a b) : M.Semi s _ _ (T.slide s a b) :=
  (T.slide_ex s a b).choose_spec.1

@[simp] theorem slide_see (s) (x : T.suf a) :
    T.slide s a b (T.see a b x) = T.see _ _ ⟨_, T.roll_mem s x.property⟩ :=
  (T.slide_ex s a b).choose_spec.2 x


end OAI.NumberTheory.ShaFiniteness.Tower
