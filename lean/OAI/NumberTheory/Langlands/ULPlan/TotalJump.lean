module

public import OAI.NumberTheory.Langlands.ULPlan.Total
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Some rules for sequences with fallback -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open scoped Ac
open Filter

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
    (P : ULPlan U C) [Serre.Available.{max u v}]
    (X Y Z : ∀ i, C i)

theorem totalMap_aid :
    P.totalMap X X (fun _ => aid _) = aid _ := by
  by_cases h : P.ok X
  · rw [totalMap,dite_eq_left ⟨h,h⟩]
    have t : P.map (P.obj X h) _ (fun i => aid (X i)) = aid _ := P.map_aid _
    rw [t,Mor.aid_seq,IsoA.hom_inv]
  · rw [totalMap,dite_eq_right (mt And.left h),totalObj,dite_eq_right h]
    exact (Mor.aid_zero _).symm

theorem totalMap_seq (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i))
    (bridge : P.ok X → P.ok Z → P.ok Y) :
    P.totalMap X Y f ≫ₐ P.totalMap Y Z g =
      P.totalMap X Z (fun i => f i ≫ₐ g i) := by
  unfold totalMap
  by_cases x : P.ok X
  · by_cases z : P.ok Z
    · have y := bridge x z
      rw [dite_eq_left ⟨x,y⟩,dite_eq_left ⟨y,z⟩,dite_eq_left ⟨x,z⟩]
      rw [P.map_seq _ (P.obj Y y)]
      simp only [Mor.seq_assoc, raₐ% IsoA.inv_hom]
    · rw [dite_eq_right (mt And.right z),dite_eq_right (mt And.right z),Mor.seq_zero]
  · rw [dite_eq_right (mt And.left x),dite_eq_right (mt And.left x),Mor.zero_seq]


variable {X Y}
theorem totalMap_congr {f g : ∀ i, Mor (X i) (Y i)}
    (h : ∀ᶠ i in U.f, f i = g i) :
    P.totalMap X Y f = P.totalMap X Y g := by
  unfold totalMap
  split
  · rw [P.map_congr_ae _ _ h]
  · rfl

open Classical in
def jump {A : Ac.{v}} (x y : A) : Mor x y :=
  if h : x = y then (IsoA.ofEq h).hom else 0

omit [Serre.Available] in
@[simp] theorem jump_self {A : Ac.{v}} (x : A) :
    jump x x = aid _ := by
  rw [jump,dite_eq_left rfl]
  rfl


theorem jump_round (e : ∀ᶠ i in U.f, X i = Y i)
    (k : P.ok X → P.ok Y) :
    P.totalMap X Y (fun _ => jump ..) ≫ₐ P.totalMap Y X (fun _ => jump ..) = aid _ := by
  rw [P.totalMap_seq _ _ _ _ _ (fun h _ => k h), ← P.totalMap_aid]
  apply P.totalMap_congr
  filter_upwards [e] with i h
  rw [← h, jump_self, Mor.aid_seq]


variable [∀ i, Measured (C i)]

omit [Serre.Available] in
theorem ranked_ok_congr (e : ∀ᶠ i in U.f, X i = Y i) :
    (U.ranked C).ok X → (U.ranked C).ok Y := by
  rintro ⟨b,h⟩
  refine ⟨b,?_⟩
  filter_upwards [e,h] with i t h
  exact t ▸ h

def rankedJump (e : ∀ᶠ i in U.f, X i = Y i) :
    IsoA ((U.ranked C).totalObj X) ((U.ranked C).totalObj Y) :=
  let e' := e.mono fun _ => Eq.symm
  ⟨_,_,jump_round _ e (ranked_ok_congr e),jump_round _ e' (ranked_ok_congr e')⟩

theorem rankedJump_square {X' Y' : ∀ i, C i} (x : ∀ᶠ i in U.f, X i = X' i)
    (y : ∀ᶠ i in U.f, Y i = Y' i)
    {f : ∀ i, Mor (X i) (Y i)} {g : ∀ i, Mor (X' i) (Y' i)}
    (h : ∀ᶠ i in U.f, f i ≫ₐ jump _ _ = jump _ _ ≫ₐ g i) :
    (U.ranked C).totalMap _ _ f ≫ₐ (rankedJump y).hom =
      (rankedJump x).hom ≫ₐ (U.ranked C).totalMap _ _ g := by
  change _ ≫ₐ (U.ranked C).totalMap _ _ _ = (U.ranked C).totalMap _ _ _ ≫ₐ _
  rw [totalMap_seq,totalMap_seq]
  · exact totalMap_congr _ h
  · exact fun a _ => ranked_ok_congr x a
  · exact fun _ => ranked_ok_congr (y.mono fun _ => Eq.symm)

end OAI.NumberTheory.Langlands.ULPlan
