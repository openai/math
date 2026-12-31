module

public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessBasic

/-! # Relative precision of gauge data -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}
  {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
  {l a b : ℤ}

namespace Gauge

/-- Entries have precision l at scale w (the bound on the gauges).
Both gauges and their inverses agree modulo filtration `l-w`. -/
structure Tether (l w : ℤ) (x y : Gauge n E (Laurent p R)) : Prop where
  left : x.Bounded w
  right : y.Bounded w
  diff : (matrix x - matrix y).Fil (l-w)
  invDiff : (matrix x⁻¹ - matrix y⁻¹).Fil (l-w)

variable {x y z x' y' : Gauge n E (Laurent p R)}

lemma Bounded.tether (hx : x.Bounded a) (l : ℤ) : Tether l a x x :=
  ⟨hx, hx, by simp, by simp⟩

namespace Tether

lemma one (l : ℤ) : Tether l 0 (1 : Gauge n E (Laurent p R)) 1 :=
  one_bounded.tether _

lemma weaken (h : Tether l a x y) {l'} (hl : l' ≤ l) (hab : a ≤ b) :
    Tether l' b x y :=
  ⟨h.left.weaken hab, h.right.weaken hab, h.diff.weaken (by omega), h.invDiff.weaken (by omega)⟩

lemma mono (h : Tether l a x y) (hab : a ≤ b) : Tether l b x y :=
  h.weaken le_rfl hab

lemma symm (h : Tether l a x y) : Tether l a y x :=
  ⟨h.right, h.left, h.diff.symm, h.invDiff.symm⟩

lemma trans (h : Tether l a x y) (g : Tether l a y z) : Tether l a x z :=
  ⟨h.left, g.right, h.diff.trans g.diff, h.invDiff.trans g.invDiff⟩

lemma inv (h : Tether l a x y) : Tether l a x⁻¹ y⁻¹ :=
  ⟨h.left.inv, h.right.inv, h.invDiff, by simpa only [inv_inv] using h.diff⟩

private lemma mul_diff (h : Tether l a x x') (g : Tether l b y y') :
    (matrix (x*y) - matrix (x'*y')).Fil (l-(a+b)) := by
  rw [map_mul, map_mul]
  apply MatFamily.Fil.trans (y := matrix x' * matrix y)
  · rw [← sub_mul]
    exact (h.diff.mul g.left.1).weaken (by omega)
  · rw [← mul_sub]
    exact (h.right.1.mul g.diff).weaken (by omega)

lemma mul (h : Tether l a x x') (g : Tether l b y y') :
    Tether l (a+b) (x*y) (x'*y') := by
  refine ⟨h.left.mul g.left, h.right.mul g.right, h.mul_diff g, ?_⟩
  rw [mul_inv_rev, mul_inv_rev, add_comm]
  exact g.inv.mul_diff h.inv

lemma contra (h : Tether l a x y) : Tether l a (contra x) (contra y) :=
  ⟨h.left.contra, h.right.contra, fun _ i j => h.invDiff _ j i, fun _ i j => h.diff _ j i⟩

lemma back (h : Tether l a x y) (σ : Equiv.Perm E) (D : ℕ) :
    Tether l a (Gauge.back σ D x) (Gauge.back σ D y) := by
  have u (x y : Gauge n E (Laurent p R))
      (h : (matrix x - matrix y).Fil (l-a)) :
      (matrix (Gauge.back σ D x) - matrix (Gauge.back σ D y)).Fil (l-a) := by
    have t := h.map (pfrobPow R p (-(D:ℤ)))
    rw [map_sub] at t
    exact fun e => t (σ e)
  refine ⟨h.left.back σ D, h.right.back σ D, u _ _ h.diff, ?_⟩
  rw [← map_inv, ← map_inv]
  exact u _ _ h.invDiff

lemma rel (h : Tether l a x y) :
    (matrix (x⁻¹ * y) - 1).Fil (l-(a+a)) := by
  have e := ((h.left.inv.tether l).mul h.symm).diff
  rwa [inv_mul_cancel, map_one] at e

end Tether
end Gauge

namespace Shelf

open Gauge

variable {m : ℕ} {L : Type} (r : Shelf (Fin n) m E L)
  {x y : L → Gauge m E (Laurent p R)}

lemma pack_diff (h : ∀ i, (Gauge.matrix (x i) - Gauge.matrix (y i)).Fil b) :
    (Gauge.matrix (r.pack x) - Gauge.matrix (r.pack y)).Fil b := by
  intro _ i j
  change ((r.fill x).val i j - (r.fill y).val i j).Fil _
  induction i, j using r.entry_induction with
  | diag => rw [r.fill_diag, r.fill_diag]; exact h _ _ _ _
  | other _ _ _ _ hj => rw [r.fill_other _ hj, r.fill_other _ hj, sub_self]; exact Laurent.zero_fil _
  | row _ _ hi => rw [r.fill_row _ hi, r.fill_row _ hi, sub_self]; exact Laurent.zero_fil _

lemma tether_pack (ha : 0 ≤ a) (h : ∀ i, Tether l a (x i) (y i)) :
    Tether l a (r.pack x) (r.pack y) := by
  refine ⟨(r.bounded_pack ha _).mpr (fun i => (h i).left),
    (r.bounded_pack ha _).mpr (fun i => (h i).right),
    r.pack_diff (fun i => (h i).diff), ?_⟩
  rw [← map_inv, ← map_inv]
  exact r.pack_diff (fun i => (h i).invDiff)

end Shelf

namespace Cable

open Gauge

variable {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {σ : Equiv.Perm E}
  {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A}

lemma tether_roll (c : Cable p G n E σ 1) (h : Tether l a (c.T x) (c.T y)) (D : ℕ) :
    Tether l (D * a) ((c.roll D).T x) ((c.roll D).T y) := by
  induction D with
  | zero =>
    rw [Nat.cast_zero, zero_mul, T_roll_zero, T_roll_zero]
    exact Tether.one l
  | succ d ih =>
    rw [Nat.cast_succ, add_comm (d:ℤ), add_mul, one_mul, T_roll_succ, T_roll_succ]
    exact h.mul (ih.back σ 1)

end Cable
end OAI.NumberTheory.Langlands.LatticeModifications
