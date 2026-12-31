module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.CouponFilm
public import OAI.Combinatorics.Langlands.GapSup

/-!
# Huge covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open Combinatorics.Langlands


open scoped Ac
open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] {sites : I → Type*}
  {c : Capsule C sites} {hc : c.Valid U} {v : Viewport U}
  {s : Set (Σ i, sites i)} {h : ℝ} {a : c.aerial.Pic v}

variable {x y : c.aerial.Frames v}

omit [Serre.Available] [∀ i, LocalCore (C i)] in
lemma Snug.inf (hx : c.Snug v s h x) (hy : c.Snug v s h y) :
    c.Snug v s h (x ⊓ y) := by
  intro ε he
  filter_upwards [hx _ (half_pos he), hy _ (half_pos he)] with i fx fy ξ hξ
  exact (gap_inf₂_right ..).trans ((add_le_add (fx ξ hξ) (fy ξ hξ)).trans_eq
    (by rw [←add_mul, add_halves]))

lemma Sold.le_sub [U.CI] (hs : c.Sold hc v s h a)
    (hh : 0 ≤ h) (ha : c.aerial.Film v h a) (hx : c.Snug v s h x) :
    a.val ≤ (c.sound v).sub x := by
  obtain ⟨y, _, _, e, hy⟩ := Supplied.snug hh ha hs.covers
  let b : c.aerial.Pic v := ⟨a.val ⊓ (c.sound v).sub x, ((elen _).sb_mono inf_le_left).trans_lt a.lt⟩
  have f : (c.sound v).Shows (y ⊓ x) b :=
    ((c.sound v).sub_inf ..).trans (congrArg (· ⊓ _) e.val)
  exact (Snapshot.val_le.mpr (hs.le ((hy.inf hx).paid hc f))).trans inf_le_right

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
