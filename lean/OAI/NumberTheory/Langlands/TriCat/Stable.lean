module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# Stable object predicates

Object classes in a `TriCat` closed under zero and two-out-of-three in triangles.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory
open scoped ZeroObject

variable (C : TriCat)

/-- A class closed under zero and two-out-of-three. -/
structure Stable (S : C → Prop) : Prop where
  zero : S 0
  left {X Y Z} : C.ext X Y Z → S Y → S Z → S X
  mid {X Y Z} : C.ext X Y Z → S X → S Z → S Y
  right {X Y Z} : C.ext X Y Z → S X → S Y → S Z

variable {C}

/-- Membership is invariant under suspension. -/
theorem Stable.susp {S : C → Prop} (h : C.Stable S) {X Y : C} (e : C.susp X Y) :
    S Y ↔ S X :=
  ⟨fun hy => h.left ⟨_, _, e⟩ h.zero hy,
   fun hx => h.right ⟨_, _, e⟩ hx h.zero⟩

theorem stable_true : C.Stable (fun _ => True) :=
  ⟨trivial, by intros; trivial, by intros; trivial, by intros; trivial⟩

theorem Stable.and {S T : C → Prop} (hs : C.Stable S) (ht : C.Stable T) :
    C.Stable (fun X => S X ∧ T X) where
  zero := ⟨hs.zero, ht.zero⟩
  left h y z := ⟨hs.left h y.1 z.1, ht.left h y.2 z.2⟩
  mid h x z := ⟨hs.mid h x.1 z.1, ht.mid h x.2 z.2⟩
  right h x y := ⟨hs.right h x.1 y.1, ht.right h x.2 y.2⟩

theorem stable_forall {ι : Sort*} {S : ι → C → Prop} (h : ∀ i, C.Stable (S i)) :
    C.Stable (fun X => ∀ i, S i X) where
  zero i := (h i).zero
  left e y z i := (h i).left e (y i) (z i)
  mid e x z i := (h i).mid e (x i) (z i)
  right e x y i := (h i).right e (x i) (y i)

end OAI.NumberTheory.Langlands.TriCat
