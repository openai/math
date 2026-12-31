module

public import OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal.Grid
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# Diagonal generation trick

Two families of steps inch the two coordinates respectively. There
is a Koszul relation in each family. Then vanishing on the positive
diagonal implies vanishing everywhere.

Pass to vanishing by taking a quotient in applications. The proof
here is a version of the one for windows:cofinal (Paper 4). We
factor transitions across cubes of labels on the diagonal, keeping
track of the remaining resolution directions using cube words.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal

open DG _root_.CategoryTheory Limits Cube

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {X : Type} [PartialOrder X] [AddCommGroup X] [IsOrderedAddMonoid X]
  {C : Type} [Category C] [Preadditive C] [Linear ℚ C]
  (F : X ⥤ C) {T : DGCat.{0}} [Stable T] (P : Enh (cpx C) T)

variable [Module ℚ X] (μ ν : X →ₗ[ℚ] ℚ)

/-- Steps progress in one of the two coordinates μ,ν; vanishing
on the positive diagonal. -/
structure Scheme : Prop where
  scale (a : Step X) : Monotone (fun q : ℚ => q • a.1)
  left : Monotone μ
  right : Monotone ν
  dark (x) : μ x = ν x → 0 ≤ μ x → Dark F P x

def UnitFor (a : Step X) : Prop := μ a.1 = 1 ∧ ν a.1 = 0

variable {F P μ ν}

lemma Scheme.mix (p : Scheme F P μ ν) {l a b}
    (ha : UnitFor μ ν a) (hb : UnitFor ν μ b)
    (ka : Killed F P (a :: l)) (kb : Killed F P (b :: l)) :
    Killed F P l := by
  intro n v e x
  let Y := walk v x
  obtain ⟨r,hdiag,hμ,hν⟩ : ∃ r, 0 ≤ μ (Y.obj ⊥) + (r + ν (Y.obj ⊥)) ∧
      0 ≤ r + μ (Y.obj ⊥) ∧ 0 ≤ r + ν (Y.obj ⊥) := by
    let u := μ (Y.obj ⊥)
    let w := ν (Y.obj ⊥)
    change ∃ r, 0 ≤ u + (r + w) ∧ 0 ≤ r + u ∧ 0 ≤ r + w
    refine ⟨|u| + |w|, ?_, ?_, ?_⟩ <;>
      linarith [neg_le_abs u, neg_le_abs w, abs_nonneg u, abs_nonneg w]
  let W : Vtx n ⥤ X := {
    obj s := Y.obj s + (r + ν (Y.obj s)) • a.1 + (r + μ (Y.obj s)) • b.1
    map f := homOfLE (add_le_add (add_le_add (Y.map f).le
      (p.scale a (add_le_add le_rfl (p.right (Y.map f).le))))
      (p.scale b (add_le_add le_rfl (p.left (Y.map f).le))))
  }
  obtain ⟨i,hi⟩ := exists_nat_ge (r + ν (Y.obj ⊤))
  obtain ⟨j,hj⟩ := exists_nat_ge (r + μ (Y.obj ⊤))
  have bottom (s : Vtx n) : Y.obj ⊥ ≤ Y.obj s := (Y.map (fun _ => homOfLE bot_le)).le
  have top (s : Vtx n) : Y.obj s ≤ Y.obj ⊤ := (Y.map (fun _ => homOfLE le_top)).le
  apply ((ka.isoSteps e x i).trans (kb.isoSteps e _ j)).through W
  · intro s
    apply p.dark
    · simp [W,ha.1,ha.2,hb.1,hb.2]
      abel
    · simpa [W,ha.1,hb.2] using hdiag.trans (add_le_add (p.left (bottom s))
        (add_le_add (le_refl r) (p.right (bottom s))))
  · intro s
    have u := p.scale a (hν.trans (add_le_add le_rfl (p.right (bottom s))))
    have w := p.scale b (hμ.trans (add_le_add le_rfl (p.left (bottom s))))
    simpa [zero_smul] using add_le_add (add_le_add (le_refl (Y.obj s)) u) w
  · intro s
    have u := p.scale a ((add_le_add le_rfl (p.right (top s))).trans hi)
    have w := p.scale b ((add_le_add le_rfl (p.left (top s))).trans hj)
    rw [show (walk v (x + i • a.1 + j • b.1)).obj s =
        Y.obj s + i • a.1 + j • b.1 by simp only [Y,walk]; abel]
    simpa only [Nat.cast_smul_eq_nsmul] using add_le_add (add_le_add (le_refl (Y.obj s)) u) w

lemma Scheme.remove (p : Scheme F P μ ν) {l a}
    (ha : UnitFor μ ν a) (ka : Killed F P (a :: l)) {w}
    (h : ∀ b ∈ w, UnitFor ν μ b) (k : Killed F P (w ++ l)) :
    Killed F P l := by
  induction w with
  | nil => exact k
  | cons b w ih =>
    rw [List.forall_mem_cons] at h
    exact ih h.2 (p.mix ha h.1 (ka.seconds w) k)

theorem Scheme.solve (p : Scheme F P μ ν)
    {l} (h : ∀ a ∈ l, UnitFor μ ν a) (kl : Killed F P l)
    {w} (g : ∀ b ∈ w, UnitFor ν μ b) (kw : Killed F P w) :
    ∀ x, Dark F P x := by
  induction l with
  | nil => exact kl.dark
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    exact ih h.2 (p.remove h.1 kl g (kw.append l))

end OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal
