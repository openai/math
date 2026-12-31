module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.CRT
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.BlendRules

/-!
# Averaging horizontal coordinates

Use the non-right coordinates as the group of positions;
right coordinate compensates so as to achieve desired width.
Verify action and Chinese remaindering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A : Type}

def stepBy (x : Option A → ℝ) (i : A → ℝ) (a : A) := i a - x (some a)

theorem offset_step (x : Option A → ℝ) : Offset (stepBy x) :=
  ⟨fun a => -x (some a), fun _ => funext fun _ => sub_eq_add_neg _ _⟩

theorem stepBy_zero : stepBy (A := A) 0 = fun i => i :=
  funext fun i => funext fun a => sub_zero (i a)

theorem stepBy_add (x y : Option A → ℝ) :
    stepBy (x+y) = fun i => stepBy y (stepBy x i) :=
  funext fun _ => funext fun _ => sub_add_eq_sub_sub _ _ _

variable [Fintype A]

def node (H : ℝ) (i : A → ℝ) : Option A → ℝ
  | some a => i a
  | none => max H 0 - width i

private theorem width_option (x : Option A → ℝ) :
    width x = x none + width (fun a => x (some a)) :=
  Fintype.sum_option x

theorem width_node (H : ℝ) (i : A → ℝ) : width (node H i) = max H 0 :=
  (width_option _).trans (sub_add_cancel (max H 0) (width i))

theorem width_node_of {H} (h : 0 ≤ H) (i : A → ℝ) : width (node H i) = H :=
  (width_node H i).trans (max_eq_left h)

theorem node_nonneg (H : ℝ) (i : A → ℝ) : 0 ≤ width (node H i) := by
  rw [width_node]; exact le_max_right _ _

private theorem coords_ext {x y : Option A → ℝ} (h : width x = width y)
    (e : ∀ a, x (some a) = y (some a)) : x = y := by
  rw [width_option, width_option y, funext e] at h
  exact funext (fun | none => add_right_cancel h | some a => e a)

namespace Increment

variable {H K : ℝ} {x : Option A → ℝ}

theorem gap (hx : Increment H K x) (i : A → ℝ) :
    node H i - node K (stepBy x i) = x := by
  refine coords_ext ?_ (fun _ => sub_sub_cancel _ _)
  rw [width_sub, width_node_of hx.big, width_node_of hx.small, hx.eq, add_sub_cancel_left]

theorem move (hx : Increment H K x) (i : A → ℝ) :
    node K (stepBy x i) = node H i - x := by
  nth_rw 2 [← hx.gap i]
  rw [sub_sub_cancel]

theorem back (hx : Increment H K x) (i : A → ℝ) :
    node K (stepBy x i) ≤ node H i := by
  rw [hx.move]; exact sub_le_self _ hx.nonneg

end Increment

/-- Horizontal diagram on coordinates, with length proportional to width. -/
structure Runway (A : Type) [Fintype A] (C : Ac) [Abel C] [Measured C] where
  X (x : Option A → ℝ) : C
  f (x y) : Mor (X x) (X y)
  rate : ℝ
  len_eq {x} (hx : 0 ≤ width x) : len C (X x) = width x * rate
  self {x} (hx : 0 ≤ width x) : f x x = aid _
  trans {x y z} (hyx : y ≤ x) (hzy : z ≤ y) (hz : 0 ≤ width z) :
    f x y ≫ₐ f y z = f x z
  epic {x y} (hyx : y ≤ x) (hy : 0 ≤ width y) : (f x y).Epic
  disjoint {x y z} (h : y ⊔ z = x) (hw : 0 ≤ width (y ⊓ z)) :
    (f x y).ker ⊓ (f x z).ker = ⊥

namespace Runway

variable {C T : Ac} [Abel C] [Measured C] [Abel T] [Measured T]
variable (R : Runway A C) (B : Blend (A → ℝ) C T)

def rack (H : ℝ) : Rack (A → ℝ) C where
  get i := R.X (node H i)
  bounded := ⟨max H 0 * R.rate, fun i => by rw [R.len_eq (node_nonneg ..), width_node]⟩

def slide (H K : ℝ) (x : Option A → ℝ) :
    Mor (B.obj (R.rack H)) (B.obj (R.rack K)) :=
  B.image _ _ (stepBy x) fun i => R.f (node H i) (node K (stepBy x i))

theorem len_obj {H} (h : 0 ≤ H) :
    len T (B.obj (R.rack H)) = H * R.rate :=
  B.len_const _ fun i => by
    change len C (R.X _) = _
    rw [R.len_eq (node_nonneg ..), width_node_of h]

theorem action : Action _ (R.slide B) where
  self _ := by
    rw [slide, stepBy_zero, ← B.image_aid]
    exact B.image_eq _ _ fun i => R.self (node_nonneg ..)
  trans hx hy := by
    unfold slide
    erw [B.seq _ _ _ (offset_step _) (offset_step _), stepBy_add]
    exact B.image_eq _ _ fun i => R.trans (hx.back i) (hy.back _) (node_nonneg ..)
  epic hx := B.epic _ _ (offset_step _) _ fun i => R.epic (hx.back i) (node_nonneg ..)

theorem crt : CRT _ (R.slide B) := by
  refine (R.action B).crt ?_ R.rate (R.len_obj B)
  intro H x y hx hy hd
  unfold slide
  erw [B.ker _ _ (offset_step x), B.ker _ _ (offset_step y),
    ← map_inf, ← map_bot (B.sub (R.rack H))]
  refine B.sub_eq _ fun i => R.disjoint ?_ ?_
  · rw [hx.move, hy.move, ← sub_inf, hd, sub_zero]
  · rw [hx.move, hy.move, ← sub_sup, width_sub, width_node_of hx.big, sub_nonneg]
    have h : x ⊔ y ≤ x+y := sup_le (le_add_of_nonneg_right hy.nonneg)
      (le_add_of_nonneg_left hx.nonneg)
    exact (width_mono h).trans_eq ((width_add _ _).trans hy.eq.symm)

end Runway
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
