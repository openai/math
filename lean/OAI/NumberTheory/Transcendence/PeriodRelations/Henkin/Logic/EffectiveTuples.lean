module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Contexts

/-!
# Effective tuple operations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic

open Effective

universe u

namespace Tup

@[effect] theorem can_get :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I),
      INPUT xs : Tup X Γ, getE xs.get) := by
  eff_intro' I X Γ (xs,h)
  eff_apply h

@[effect] theorem can_tab :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I),
      INPUT f, getE (tab (Γ := Γ) (X := X) f)) := by
  eff_intro' I X Γ f j
  rw [get_tab]
  eff

@[effect] theorem can_nil :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)],
      getE (nil (X := X))) := by
  eff_intro' I X j
  eff_abort
  exact Fin.elim0 j

@[effect] theorem can_head :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I) (i : I),
      INPUT xs : Tup X (i :: Γ), getE xs.head) := by
  eff_intro' I X Γ i xs
  eff_change getE (xs.get 0)
  eff

@[effect] theorem can_tail :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I) (i : I),
      INPUT xs : Tup X (i :: Γ), getE xs.tail) := by
  eff_intro' I X Γ i xs j
  eff_change getE (xs.get j.succ)
  eff

@[effect] theorem can_cons :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I) (i : I),
      INPUT (x : X i) (xs : Tup X Γ), getE (cons x xs)) := by
  eff_intro' I X Γ i x xs j
  eff_cases h : j.val = 0
  · eff
  · have : j = 0 := Fin.ext h
    subst j
    eff_change getE x
    eff
  · rw [← Fin.succ_pred j (fun e => h (congrArg Fin.val e)), get_cons_succ]
    eff (full)

@[effect] theorem can_map :
    Can (ALL (I : Type u) [ERep I]
      (X : I → Type u) [∀ i, ERep (X i)]
      (Y : I → Type u) [∀ i, ERep (Y i)],
      INPUT (Γ : List I) (f : ∀ i, X i → Y i) (xs : Tup X Γ), getE (xs.map f)) := by
  eff_intro' I X Y Γ f xs j
  rw [get_map]
  eff

@[effect] theorem can_append :
    Can (ALL (I : Type u) [ERep I]
      (X : I → Type u) [∀ i, ERep (X i)] (Δ : List I),
      INPUT (ys : Tup X Δ) (Γ : List I) (xs : Tup X Γ), getE (xs.append ys)) := by
  eff_intro' I X Δ ys
  eff_rec ih on Γ => Γ.length
  eff_intro xs
  eff_destruct! Γ with [] [i Γ']
  · eff_change getE ys
    eff
  · eff_have := ih Γ' (by simp) xs.tail
    · eff
    · eff
    eff_change getE (cons xs.head (xs.tail.append ys))
    eff

@[effect] theorem can_split :
    Can (ALL (I : Type u) [ERep I]
      (X : I → Type u) [∀ i, ERep (X i)] (Δ : List I),
      INPUT (Γ : List I) (xs : Tup X (Γ ++ Δ)), getE xs.left ∧ₑ getE xs.right) := by
  eff_intro' I X Δ
  eff_rec ih on Γ => Γ.length
  eff_destruct! Γ with [] [i Γ']
  · eff_intro xs
    eff_change getE (nil (X := X)) ∧ₑ getE xs
    eff
  · eff_change INPUT xs : Tup X (i :: (Γ' ++ Δ)),
      getE (cons xs.head xs.tail.left) ∧ₑ getE xs.tail.right
    eff_intro xs
    eff_have := ih Γ' (by simp) xs.tail
    · eff
    · eff
    eff

end Tup

namespace Var

@[effect] theorem can_ix :
    Can (ALL (I : Type u) (Γ : List I) (i : I), INPUT v : Var Γ i, getE v.ix) := by
  eff_intro I Γ i (v,h)
  eff_apply h

@[effect] theorem can_mk :
    Can (ALL (I : Type u) (Γ : List I) (i : I), INPUT j : Fin Γ.length, ALL h,
      getE (mk (Γ := Γ) (i := i) j h)) := by
  eff_intro I Γ i (j,h) _
  eff_apply h

@[effect] theorem can_decEq :
    Can (ALL (I : Type u) (Γ : List I) (i : I), decEqE (Var Γ i)) := by
  eff_intro I Γ i x y
  rw [show (x = y) = (x.ix = y.ix) from propext ⟨congrArg _, ext⟩]
  eff

def equiv {I : Type u} (Γ : List I) (i : I) :
    {j : Fin Γ.length // Γ.get j = i} ≃ Var Γ i where
  toFun x := ⟨x.1,x.2⟩
  invFun v := ⟨v.ix,v.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[effect] theorem can_listAll :
    Can (ALL (I : Type u) [ERep I], decEqE I ⟶ₑ
      INPUT (Γ : List I) (i : I), listAll (Var Γ i)) := by
  eff_intro' I Γ i
  eff_have : finData (Var Γ i)
  · eff_apply can_finData_transfer _ _ (equiv Γ i)
    · eff_split
      · eff_intro (x,h)
        eff_apply h
      · eff_intro (x,h)
        eff_apply h
    · eff
  eff

@[effect] theorem can_enum :
    Can (ALL (I : Type u) [ERep I], decEqE I ⟶ₑ
      INPUT (Γ : List I) (i : I), enumerate (Var Γ i)) := by eff

end Var

namespace Tup

@[effect] theorem can_atVar :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I) (i : I),
      INPUT (xs : Tup X Γ) (v : Var Γ i), getE (xs.atVar i v)) := by
  eff_intro' I X Γ i xs (v,h)
  obtain ⟨j,rfl⟩ := v
  eff_change getE j at h
  eff_change getE (xs.get j)
  eff

@[effect] theorem can_tabVar :
    Can (ALL (I : Type u) [ERep I] (X : I → Type u) [∀ i, ERep (X i)],
      INPUT (Γ : List I) (f : ∀ i, Var Γ i → X i), getE (tabVar f)) := by
  eff_intro' I X Γ f
  unfold tabVar
  eff

@[effect] theorem can_enum :
    Can (ALL (I : Type u) [ERep I] (X : I → Type u) [∀ i, ERep (X i)],
      (INPUT i, enumerate (X i)) ⟶ₑ INPUT Γ, enumerate (Tup X Γ)) := by
  eff_intro' I X Γ
  eff_enum tab
  · exact fun xs => ⟨_, tab_get xs⟩
  · eff
  · eff

theorem eq_iff {I : Type u} {X : I → Type u} {Γ : List I} (xs ys : Tup X Γ) :
    xs = ys ↔ ∀ j, xs.get j = ys.get j :=
  ⟨by rintro rfl _; rfl, ext⟩

@[effect] theorem can_semiEq :
    Can (ALL (I : Type u) [ERep I] (X : I → Type u) [∀ i, ERep (X i)],
      (INPUT i, semiEqE (X i)) ⟶ₑ INPUT Γ, semiEqE (Tup X Γ)) := by
  eff_intro' I X Γ xs ys
  rw [eq_iff xs ys]
  eff

@[effect] theorem can_decEq :
    Can (ALL (I : Type u) [ERep I] (X : I → Type u) [∀ i, ERep (X i)],
      (INPUT i, decEqE (X i)) ⟶ₑ INPUT Γ, decEqE (Tup X Γ)) := by
  eff_intro' I X Γ xs ys
  rw [eq_iff xs ys]
  eff

theorem can_find :
    Can (ALL (I : Type u) (X : I → Type u) [∀ i, ERep (X i)] (Γ : List I)
      (p : (j : Fin Γ.length) → X (Γ.get j) → Prop),
      (INPUT j, FIND x, p j x) ⟶ₑ
      FIND xs : Tup X Γ, ∀ j, p j (xs.get j)) := by
  eff_intro' I X Γ p +h
  eff_obtain f hf := can_choose_find _ _ p
  · eff
  · eff_apply h
  eff_use tab f
  · eff
  · simpa only [get_tab] using hf

end Tup
