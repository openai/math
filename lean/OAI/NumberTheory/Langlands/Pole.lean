module

public import OAI.CategoryTheory.Langlands.FBWin
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Pole parts

For a formal bundle `B`, take the union of the windows under the prefix
inclusions as a group `Pole B`. In this group pieces of finite width can
be compared and operated on without first specifying a common width.

This construction uses elements in the chosen model of the abelian
category; no compatibility of elements with functors between different
categories should be assumed. Relations for any fixed finite list of
windows are computed in a common larger window.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C]

namespace Pole

def sys (B : FB C) (a b : ℝ) (h : a ≤ b) :
    El (win a B) →+ El (win b B) where
  toFun := (up B h).act
  map_zero' := Mor.map_zero _
  map_add' := Mor.map_add _

instance sysDirected (B : FB C) :
    DirectedSystem (fun a => El (win a B)) (sys B · · ·) where
  map_self {a} x := by change up B (le_refl a) x = x; simp
  map_map {_ _ _} h k x := by
    change up B k (up B h x) = up B (h.trans k) x
    rw [← Mor.seq_apply, up_trans]

end Pole

/-- Pole parts: the union of all prefix windows of a formal bundle. -/
def Pole (B : FB C) :=
  DirectLimit (fun a => El (win a B)) (Pole.sys B)

namespace Pole

instance (B : FB C) : AddCommGroup (Pole B) := by unfold Pole; infer_instance

def incl (B : FB C) (a : ℝ) : El (win a B) →+ Pole B where
  toFun x := ⟦⟨a,x⟩⟧
  map_zero' := (DirectLimit.zero_def a).symm
  map_add' x y := (DirectLimit.add_def (f := sys B) (G := fun r => El (win r B)) a x y).symm

variable {B D : FB C} {a b : ℝ}

theorem exists_incl (x : Pole B) : ∃ a y, incl B a y = x :=
  DirectLimit.induction _ (fun a x => ⟨a,x,rfl⟩) x

theorem incl_injective (B : FB C) (a : ℝ) : Function.Injective (incl B a) := by
  intro x y h
  obtain ⟨b,h,k,e⟩ := Quotient.exact h
  exact monic_up B h e

@[simp] theorem incl_up (h : a ≤ b) (x : El (win a B)) :
    incl B b (up B h x) = incl B a x := by
  apply Quotient.sound
  refine ⟨b, le_rfl, h, ?_⟩
  change up B (le_refl b) _ = _
  rw [up_rfl, Mor.aid_apply]
  rfl

theorem exists_ge (a : ℝ) (x : Pole B) : ∃ b ≥ a, ∃ y, incl B b y = x := by
  obtain ⟨c,y,rfl⟩ := exists_incl x
  exact ⟨max a c, le_max_left .., _, incl_up (le_max_right a c) y⟩

def mapFun (f : Mor B D) : Pole B → Pole D :=
  DirectLimit.lift (sys B) (fun a x => incl D a ((win a).map f x))
    fun a b h x => by
      change _ = incl D b ((win b).map f (up B h x))
      rw [← Mor.seq_apply, up_nat, Mor.seq_apply, incl_up]

def map (f : Mor B D) : Pole B →+ Pole D where
  toFun := mapFun f
  map_zero' := by
    rw [← map_zero (incl B 0)]
    change incl D 0 ((win 0).map f 0) = 0
    simp
  map_add' := DirectLimit.induction₂ (sys B) fun a x y => by
    change mapFun f (incl B a x + incl B a y) =
      incl D a ((win a).map f x) + incl D a ((win a).map f y)
    rw [← map_add, ← map_add, ← Mor.map_add]
    rfl

@[simp] theorem map_incl (f : Mor B D) (a : ℝ) (x : El (win a B)) :
    map f (incl B a x) = incl D a ((win a).map f x) := rfl

@[simp] theorem map_aid (x : Pole B) : map (aid B) x = x := by
  obtain ⟨a,y,rfl⟩ := exists_incl x
  simp
@[simp] theorem map_seq {E : FB C} (f : Mor B D) (g : Mor D E) (x : Pole B) :
    map (f ≫ₐ g) x = map g (map f x) := by
  obtain ⟨a,y,rfl⟩ := exists_incl x
  simp

/-- Lowering through a depth t, clamped to 0. -/
def lower (t : ℝ) : Pole B →+ Pole B :=
  map (tau t B)

theorem lower_map (t : ℝ) (f : Mor B D) (x : Pole B) :
    lower t (map f x) = map f (lower t x) := by
  unfold lower
  rw [← map_seq, ← tau_nat, map_seq]

@[simp] theorem lower_incl (t : ℝ) (x : El (win a B)) :
    lower t (incl B a x) = incl B a (tau t (win a B) x) := rfl

theorem lower_nonpos (ha : a ≤ 0) (x : Pole B) : lower a x = x := by
  unfold lower
  rw [tau_nonpos ha, map_aid]

@[simp] theorem lower_zero (x : Pole B) : lower 0 x = x := lower_nonpos le_rfl _

theorem lower_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (x : Pole B) :
    lower a (lower b x) = lower (a + b) x := by
  unfold lower
  rw [add_comm, tau_add hb ha, map_seq]

theorem lower_comm (a b : ℝ) (x : Pole B) : lower a (lower b x) = lower b (lower a x) :=
  lower_map _ (tau _ _) _

theorem lower_sub_incl (h : a ≤ b) (x : El (win b B)) :
    lower (b-a) (incl B b x) = incl B a (down B h x) := by
  rw [lower_incl, ← down_up B h, Mor.seq_apply, incl_up]

theorem lower_same (x : El (win a B)) : lower a (incl B a x) = 0 := by
  rw [lower_incl, tau_win, Mor.zero_apply, map_zero]

theorem lower_eq_zero (a : ℝ) (x : Pole B) :
    lower a x = 0 ↔ ∃ y, incl B a y = x := by
  constructor
  · obtain ⟨b,h,z,rfl⟩ := exists_ge a x
    rw [lower_incl]
    intro e
    have e' : tau a (win b B) z = 0 := incl_injective B b (by simpa)
    obtain ⟨y, rfl⟩ := (exact_up_tau B h z).mp e'
    exact ⟨y,(incl_up h y).symm⟩
  · rintro ⟨y,rfl⟩
    exact lower_same y

theorem lower_killed_mono (h : a ≤ b) {x : Pole B} (ha : lower a x = 0) :
    lower b x = 0 := by
  rw [lower_eq_zero] at ha ⊢
  obtain ⟨y,rfl⟩ := ha
  exact ⟨_,incl_up h y⟩

theorem lower_surjective (a : ℝ) : Function.Surjective (lower (B := B) a) := by
  intro x
  rcases le_total a 0 with h | h
  · exact ⟨_,lower_nonpos h x⟩
  obtain ⟨b,y,rfl⟩ := exists_incl x
  have hb : b ≤ a + b := le_add_of_nonneg_left h
  obtain ⟨z,rfl⟩ := epic_down B hb y
  exact ⟨incl B _ z, by simpa using lower_sub_incl hb z⟩

end Pole

end OAI.NumberTheory.Langlands
