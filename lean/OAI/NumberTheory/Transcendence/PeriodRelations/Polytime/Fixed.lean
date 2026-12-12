module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Static

/-!
# Static bounds
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

universe u

/-! ### `pt!` and `pt_freeze` examples -/

example :
    CanPT (ALLP (α : Type) (f : α → ℕ) (x : α),
      StaticHigh α ⟶ₚ Static f ⟶ₚ Static x ⟶ₚ Static (f x)) := by
  pt!

example :
    CanPT (ALLP (α : Type) (f : α → ℕ) (x : α) (_ : f x = 1),
      StaticHigh α ⟶ₚ Static f ⟶ₚ Static x ⟶ₚ Get (f x)) := by
  pt_intro α f x h _ _ _
  pt_freeze α f x h => pt

theorem thawN :
    CanPT (ALLP n : ℕ, Static n ⟶ₚ Get n) := by
  pt_intro n _
  pt_freeze n => pt

theorem static_get :
    CanPT (ALLP p : Prop, Static p ⟶ₚ Get p) := by
  have k (p : Prop) : CanPT (Get p) :=
    (canPT_word _).mpr ⟨_,rfl⟩
  pt_intro p _
  pt_freeze p => pt_apply (k p)

@[pt_rule] theorem static_prop :
    CanPT (INPUTP p : Prop, Static p) := by
  pt_intro p
  pt_cases h : p
  · pt
  · rw [eq_true h]; pt
  · rw [eq_false h]; pt

/-- Static uniformization. -/
theorem byStatic {α : Type} {s : Shape} {A : α → PTask s}
    (h : ∀ x, CanPT (A x)) :
    CanPT (ALLP x, Static x ⟶ₚ A x) := by
  pt_intro x _
  pt_freeze x => pt_apply (h x) pt_stop

theorem fixed_le :
    CanPT (ALLP n m : ℕ, Fixed m ⟶ₚ ALLP _ : n ≤ m, Fixed n) := by
  pt_intro n m h hnm
  pt_obtain k hk := h
  pt_use k
  pt_split
  · pt
  · exact hnm.trans hk

@[pt_rule low] theorem fixed_static :
    CanPT (ALLP n : ℕ, Static n ⟶ₚ Fixed n) := by
  pt_intro n _
  pt_use n
  pt_split
  · pt
  · exact le_rfl

theorem little_fixed :
    CanPT (ALLP n : ℕ, Fixed n ⟶ₚ Little n) := by
  pt_intro n h
  pt_obtain m hm := h
  pt_use m
  · pt [thawN]
  · exact hm

theorem static_fixed :
    CanPT (INPUTP n : ℕ, Fixed n ⟶ₚ Static n) := by
  have claim (m : ℕ) : CanPT (INPUTP n : ℕ, ALLP _ : n ≤ m, Static n) := by
    induction m with
    | zero =>
      pt_intro n h
      rw [show n = 0 by omega]
      pt
    | succ m ih =>
      pt_intro n h
      pt_cases e : n = m + 1
      · pt
      · rw [e]; pt
      · pt_apply ih n (by omega)
        pt
  pt_intro n h
  pt_obtain m hm := h
  pt_freeze m =>
    pt_apply (claim m) n hm
    pt

theorem fixedBoundPT :
    CanPT (ALLP (α : Sort u) (f : α → ℕ),
      (ALLP x, Fixed (f x)) ⟶ₚ SOMEP n : ℕ, Ensure (∀ x, f x ≤ n) (Static n)) := by
  classical
  let e := Freeze.low ℕ
  let g := Function.invFun e.key
  have eq (n : ℕ) : g (e.key n) = n := Function.leftInverse_invFun e.inj n
  refine ⟨fun k => e.key (g k), ?_, ?_⟩
  · intro _ _ x hx
    exact Plot.freeze (s := sₚ) hx (fun k _ => e.key (g k)) (fun _ => Plot.fixed_key _)
  · refine fun α f k hk => ⟨g k,?_,rfl⟩
    intro x
    obtain ⟨n,h,(he : k = e.key n)⟩ := hk x
    rw [he,eq]; exact h

theorem fixed_map₂ (f : ℕ → ℕ → ℕ) :
    CanPT (ALLP a b : ℕ, Fixed a ⟶ₚ Fixed b ⟶ₚ Fixed (f a b)) := by
  pt_intro a b ha hb
  pt_obtain c hc := ha
  pt_obtain d hd := hb
  pt_freeze c d =>
    pt_use (Finset.range (c+1)).sup (fun i => (Finset.range (d+1)).sup (f i))
    pt_split
    · pt
    · exact Finset.le_sup_of_le (b := a) (by simpa) (Finset.le_sup (f := f a) (b := b) (by simpa))

@[pt_rule] theorem fixed_add :
    CanPT (ALLP a b : ℕ, Fixed a ⟶ₚ Fixed b ⟶ₚ Fixed (a+b)) :=
  fixed_map₂ (fun a b => a+b)

@[pt_rule] theorem static_add :
    CanPT (ALLP a b : ℕ, Static a ⟶ₚ Static b ⟶ₚ Static (a+b)) := by pt!

@[pt_rule] theorem fixed_mul :
    CanPT (ALLP a b : ℕ, Fixed a ⟶ₚ Fixed b ⟶ₚ Fixed (a*b)) :=
  fixed_map₂ (fun a b => a*b)

@[pt_rule] theorem static_mul :
    CanPT (ALLP a b : ℕ, Static a ⟶ₚ Static b ⟶ₚ Static (a*b)) := by pt!

@[pt_rule] theorem fixed_sub :
    CanPT (ALLP a b : ℕ, Fixed a ⟶ₚ Fixed b ⟶ₚ Fixed (a-b)) :=
  fixed_map₂ (fun a b => a-b)

@[pt_rule] theorem static_sub :
    CanPT (ALLP a b : ℕ, Static a ⟶ₚ Static b ⟶ₚ Static (a-b)) := by pt!

@[pt_rule] theorem fixed_pow :
    CanPT (ALLP a b : ℕ, Fixed a ⟶ₚ Fixed b ⟶ₚ Fixed (a^b)) :=
  fixed_map₂ (fun a b => a^b)

@[pt_rule] theorem static_pow :
    CanPT (ALLP a b : ℕ, Static a ⟶ₚ Static b ⟶ₚ Static (a^b)) := by pt!

@[pt_rule] theorem fixed_max :
    CanPT (ALLP a b : ℕ, Fixed a ⟶ₚ Fixed b ⟶ₚ Fixed (max a b)) :=
  fixed_map₂ (fun a b => max a b)

@[pt_rule] theorem static_max :
    CanPT (ALLP a b : ℕ, Static a ⟶ₚ Static b ⟶ₚ Static (max a b)) := by pt!

@[pt_rule] theorem fixed_min :
    CanPT (ALLP a b : ℕ, Fixed a ⟶ₚ Fixed b ⟶ₚ Fixed (min a b)) :=
  fixed_map₂ (fun a b => min a b)

@[pt_rule] theorem static_min :
    CanPT (ALLP a b : ℕ, Static a ⟶ₚ Static b ⟶ₚ Static (min a b)) := by pt!

@[pt_rule] theorem fixed_succ :
    CanPT (ALLP n : ℕ, Fixed n ⟶ₚ Fixed n.succ) := by
  pt_intro n _
  rw [Nat.succ_eq_add_one]
  pt

@[pt_rule] theorem static_succ :
    CanPT (ALLP n : ℕ, Static n ⟶ₚ Static n.succ) := by pt!

theorem nat_pow_const (k : ℕ) :
    CanPT (INPUTP n : ℕ, Get (n^k)) := by
  induction k with
  | zero => pt_intro n; rw [pow_zero]; pt
  | succ k ih => pt_intro n; rw [pow_succ]; pt

@[pt_rule] theorem little_pow :
    CanPT (ALLP a k : ℕ, Little a ⟶ₚ Fixed k ⟶ₚ Little (a^k)) := by
  pt_intro a k ha hk
  pt_obtain b hb := ha
  pt_obtain d hd := hk
  pt_use (b+1)^d
  · pt_freeze d =>
      pt_apply (nat_pow_const d)
      pt
  · exact (Nat.pow_le_pow_left (show a ≤ b+1 by omega) k).trans (Nat.pow_le_pow_right (by omega) hd)

theorem nat_pow_static :
    CanPT (INPUTP a : ℕ, ALLP k : ℕ, Static k ⟶ₚ Get (a^k)) := by
  pt_intro a k _
  pt_freeze k =>
    pt_apply (nat_pow_const k)
    pt

@[pt_rule] theorem nat_pow_fixed :
    CanPT (INPUTP a k : ℕ, Fixed k ⟶ₚ Get (a^k)) := by
  pt_intro a k _
  pt_apply nat_pow_static a k
  · pt
  · pt_apply static_fixed <;> pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
