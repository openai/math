module

public import OAI.NumberTheory.Langlands.LMS.Mix.Fiber.Pair
public import OAI.NumberTheory.Langlands.BT.FiniteProduct
public import OAI.NumberTheory.Langlands.Weight.BTWeight

/-!
# Total unit space of mixed points

Product geometry via the finite support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

def Space (S : LMS C) (X : C) : Type u :=
  ∀ g, Fiber S g X

namespace Space

open Geometry.Langlands

instance : Lattice (Space S X) := by unfold Space; infer_instance
instance : Zero (Space S X) := ⟨fun _ => 0⟩

theorem le_def (x y : Space S X) : x ≤ y ↔ ∀ g, x g ≤ y g := Iff.rfl

@[simp] theorem zero_apply (g : Rows.Grade C) : (0 : Space S X) g = 0 := rfl

@[simp] theorem inf_apply (x y : Space S X) (g) : (x ⊓ y) g = x g ⊓ y g := rfl

@[simp] theorem sup_apply (x y : Space S X) (g) : (x ⊔ y) g = x g ⊔ y g := rfl

theorem sub (h : IsZeroA X) : Subsingleton (Space S X) :=
  ⟨fun _ _ => funext fun _ => (Fiber.sub (by simp [supp_zero h])).elim ..⟩

def repr (S : LMS C) (X : C) :
    Space S X ≃o
      ∀ i : supp X, Weight ⟨_, (compRow i.2).dim_pos⟩ (S (compRow i.2)) where
  toFun x i := ⟨x _ ⟨i.2⟩⟩
  invFun x g h := (x ⟨g, h.down⟩).val
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h g k => h ⟨g, k.down⟩, fun h i => h i.1 ⟨i.2⟩⟩

instance : Ranked (Space S X) := BT.FiniteProduct.ranked (repr S X)
instance : BT (Space S X) := BT.FiniteProduct.bt (repr S X)
instance : MetricSpace (Space S X) := BT.FiniteProduct.metric (repr S X)
instance : CompleteSpace (Space S X) := BT.FiniteProduct.complete (repr S X)
instance : CAT0 (Space S X) := BT.FiniteProduct.cat (repr S X)
instance : BTMetric (Space S X) := BT.FiniteProduct.btMetric (repr S X)
instance [S.Cone] : BTCone (Space S X) := BT.FiniteProduct.cone (repr S X) rfl

@[simp] theorem shift_apply (x : Space S X) (t g) : shift x t g = (x g).offset t := rfl

theorem rk_eq (x : Space S X) : rk x = total X fun g => (x g).val := by
  rw [total, ← Finset.sum_attach]
  change ∑ i, rk (repr S X x i) = ∑ i : supp X, (x i.1).val
  apply Finset.sum_congr rfl
  intro i _
  rw [Fiber.val, dite_eq_left i.2]; rfl

theorem dist_sq (x y : Space S X) : dist x y ^ 2 = total X fun g => (x g).dsq (y g) := by
  rw [BT.FiniteProduct.dist_sq (repr S X), total, ← Finset.sum_attach (supp X)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Weight.dist_sq, Fiber.dsq, dite_eq_left i.2]; rfl

theorem mass_eq (S : LMS C) (X : C) : BT.mass (Space S X) = mass X := by
  rw [mass, total, ← Finset.sum_attach]
  change ∑ i : supp X, BT.mass (Weight _ (S (compRow i.2))) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [Weight.mass_eq, S.mass, mul_one, (compPart i.2).weight]

theorem rk_zero : rk (0 : Space S X) = 0 := by
  rw [rk_eq, total]
  exact Finset.sum_eq_zero fun _ h => by
    rw [Fiber.val_eq (compPart h), zero_apply, Fiber.read_zero, S.rk_zero, mul_zero]

theorem gap_eq (x y : Space S X) :
    gap x y = total X (fun g => (x g).diff (y g)) := by
  simp [gap, rk_eq, total, Fiber.diff, Finset.sum_sub_distrib]

/-! ## Additive operations -/

def tr (e : IsoA X Y) (x : Space S X) : Space S Y :=
  fun g => Fiber.tr e (x g)

def pair (x : Space S X) (y : Space S Y) : Space S (bip X Y) :=
  fun g => Fiber.pair (x g) (y g)

theorem rk_tr (e : IsoA X Y) (x : Space S X) : rk (tr e x) = rk x := by
  simp only [rk_eq, tr, Fiber.val_tr, total, supp_iso e]

theorem rk_pair (x : Space S X) (y : Space S Y) :
    rk (pair x y) = rk x + rk y := by
  rw [rk_eq, rk_eq, rk_eq]
  exact total_bip (fun _ h => Fiber.val_off h _) (fun _ h => Fiber.val_off h _)
    (fun _ => Fiber.val_pair ..)

theorem gap_shear (x y : Space S X) :
    gap (tr (bip.shear (aid X)) (pair x y)) (pair x y) = gap x y := by
  have e : supp (bip X X) = supp X := by ext; simp [mem_supp_bip]
  simp only [gap_eq, tr, pair, Fiber.shear, total, e]

theorem pair_interval {x x' : Space S X} {y : Space S Y} {z}
    (h : pair x y ≤ z) (h' : z ≤ pair x' y) :
    ∃ t, z = pair t y := by
  choose t ht using fun g => Fiber.interval (h g) (h' g)
  exact ⟨t, (funext ht).symm⟩

theorem pair_sep (h : Sep X Y) (z : Space S (bip X Y)) :
    ∃ x y, z = pair x y := by
  choose x y he using fun g => Fiber.pair_sep h (z g)
  exact ⟨x, y, (funext he).symm⟩

end Space
end OAI.NumberTheory.Langlands.LMS.Mix
