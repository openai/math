module

public import OAI.NumberTheory.Langlands.Shape.ShapeBox
public import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Box calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {s t : Shape} {X Y : s.pos → C}

@[simp] theorem box_top (s : Shape) (X : s.pos → C) :
    s.box (fun i => (⊤ : Sb (X i))) = ⊤ := by
  induction s with
  | one | leaf => rfl
  | pair s t h k => rw [box_pair, h, k, Sb.top_tensor_top]

theorem box_mono {p q : ∀ i, Sb (X i)} (h : ∀ i, p i ≤ q i) : s.box p ≤ s.box q := by
  induction s with
  | one => exact le_rfl
  | leaf => exact h ()
  | pair s t ih ik =>
    rw [box_pair, box_pair]
    exact Sb.tensor_mono (ih (fun _ => h _)) (ik (fun _ => h _))

section RightExact

variable [TensorRightExact C]

theorem box_push (f : ∀ i, Mor (X i) (Y i)) (p : ∀ i, Sb (X i)) :
    s.box (fun i => (f i).push (p i)) = (s.map f).push (s.box p) := by
  induction s with
  | one => rw [box_one, box_one, map_one, Mor.aid_push]
  | leaf => rfl
  | pair s t ih ik => rw [box_pair, box_pair, map_pair, Sb.push_tensor, ih, ik]

theorem range_map (f : ∀ i, Mor (X i) (Y i)) :
    (s.map f).range = s.box (fun i => (f i).range) := by
  simpa using (box_push f (fun _ => ⊤)).symm

end RightExact

section Exact

variable [TensorExact C]

theorem monic_map {f : ∀ i, Mor (X i) (Y i)} (h : ∀ i, (f i).Monic) :
    (s.map f).Monic := by
  induction s with
  | one => rw [map_one]; intro a b e; simpa using e
  | leaf => exact h ()
  | pair s t ih ik =>
    rw [map_pair]
    exact (ih (fun _ => h _)).tensor (ik (fun _ => h _))

theorem box_inf (p q : ∀ i, Sb (X i)) :
    s.box (fun i => p i ⊓ q i) = s.box p ⊓ s.box q := by
  induction s with
  | one => simp only [box_one, inf_idem]
  | leaf => rfl
  | pair s t ih ik =>
    rw [box_pair, box_pair, box_pair, ih, ik, Sb.tensor_eq_inf, Sb.tensor_eq_inf,
      Sb.tensor_eq_inf, (tLeft_exact _).sub_inf, (tRight_exact _).sub_inf]
    exact inf_inf_inf_comm ..

end Exact

end OAI.NumberTheory.Langlands.Shape
