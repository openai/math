module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Zoom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Stripes

/-!
# Finite infima of stripes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable [Arith.Compatible R]

def stripe (a : Sb X) (b : Sb Y) : Sb (X ⊗ₒ Y) :=
  a.tensor ⊤ ⊔ (⊤ : Sb X).tensor b

def Striped (s : Sb (X ⊗ₒ Y)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (a : Fin n → Sb X) (b : Fin n → Sb Y),
    dist s (Finset.univ.inf fun i ↦ stripe (a i) (b i)) < ε

namespace Striped

lemma top : Striped (⊤ : Sb (X ⊗ₒ Y)) :=
  fun _ h ↦ ⟨0, Fin.elim0, Fin.elim0, by simpa⟩

lemma inf {s t : Sb (X ⊗ₒ Y)} (h : Striped s) (g : Striped t) :
    Striped (s ⊓ t) := by
  intro ε pos
  obtain ⟨n,a,b,l⟩ := h _ (half_pos pos)
  obtain ⟨m,c,d,k⟩ := g _ (half_pos pos)
  let e : Fin (n + m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  refine ⟨_,Sum.elim a c ∘ e,Sum.elim b d ∘ e,?_⟩
  have key : Finset.univ.inf (fun i ↦ stripe ((Sum.elim a c ∘ e) i) ((Sum.elim b d ∘ e) i)) =
      Finset.univ.inf (fun i ↦ stripe (a i) (b i)) ⊓ Finset.univ.inf (fun i ↦ stripe (c i) (d i)) := by
    apply eq_of_forall_le_iff
    intro u
    simp only [le_inf_iff, Finset.le_inf_iff, Finset.mem_univ, forall_true_left,
      Function.comp_apply]
    rw [e.symm.surjective.forall]; simp
  rw [key]
  exact lt_of_le_of_lt (le_of_add_le_of_nonneg_right (rdist_sup_add_rdist_inf ..) (rdist_nonneg ..))
    ((add_lt_add l k).trans_eq (add_halves _))

lemma infs {J : Type} {s : J → Sb (X ⊗ₒ Y)} (K : Finset J) (h : ∀ j, Striped (s j)) :
    Striped (K.inf s) :=
  Finset.inf_induction top (fun _ a _ ↦ inf a) fun _ _ ↦ h _

end Striped

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {t : VTape R G}

namespace Print
variable {p : Print X} {q : Print Y}

lemma exists_seen (v : t.Valid) (e : ∀ i, x.Emb (p.src i))
    {a : x.space.Cut} (h : x.space.Clear a) : ∃ A, p.Seen e a A :=
  p.exists_shows _ fun i ↦ v.clear_insert _ (p.tick i).clear h

lemma striped [StripeReturn R] (v : t.Valid) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (P : LProfile G) (e : ∀ i, (t.leaf r).Emb (p.src i))
    (f : ∀ i, (t.leaf s).Emb (q.src i))
    (z : (p.pair q).Zoom fun i ↦ (e i).pair (f i))
    {S} (h : (p.pair q).Seen (fun i ↦ (e i).pair (f i)) (t.diagonal r s P) S) :
    Striped S := by
  intro ε pos
  let m := mass ((t.leaf r).pair (t.leaf s))
  have mp : 0 < m := by
    rw [show m = _ from mass_pair _ _, Scatter.mass_leaf v hr.le, Scatter.mass_leaf v hs.le]
    exact mul_pos (mul_pos v.mult_pos hr) (mul_pos v.mult_pos hs)
  let c := len _ (X ⊗ₒ Y) / m
  have cp : 0 < c + 1 := sub_lt_iff_lt_add.mp
    (lt_of_lt_of_le (sub_neg.mpr zero_lt_one) (div_nonneg ((len _).nonneg _) mp.le))
  obtain ⟨n,a,b,ac,bc,_,d⟩ := v.approx_diagonal hr.le hs.le P (div_pos pos cp)
  choose x hx using fun i ↦ exists_seen v e (ac i)
  choose y hy using fun i ↦ exists_seen v f (bc i)
  rw [← Finset.inf_univ_eq_iInf] at d
  refine ⟨n,x,y,?_⟩
  exact (Seen.dist z mp h (Seen.infs z (fun i ↦ (hx i).stripe (hy i)) Finset.univ)).trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (lt_add_one c).le dist_nonneg)
      ((lt_div_iff₀' cp).mp d))

end Print
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
