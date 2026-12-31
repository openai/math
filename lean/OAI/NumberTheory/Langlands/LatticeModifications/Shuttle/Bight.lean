module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Loader
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Short generator graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG

variable {D E : DGCat.{0}} [Stable D] [Stable E] {G : Graph} {I : Type}

/-- Each ordered pair admits a common short range (one-sided suffices). -/
def Bight (P : I → Price D.triCat) (x : G.Rep D.Obj) : Prop :=
  ∀ a b, ∃ i p, (P i).High p (x.obj a) ∧ (P i).Low (p+1) (x.obj b)

variable {P : I → Price D.triCat} {Q : I → Price E.triCat}
  {x : G.Rep D.Obj} {y : G.Rep E.Obj} {α : D.Obj ⥤ E.Obj}

lemma Bight.pull (n : Bight Q y) (d : ∀ i, (P i).Display (Q i) α) (e : x.post α ≅ y) :
    Bight P x := by
  intro a b
  obtain ⟨i,p,h,k⟩ := n a b
  exact ⟨i,p, (d i).high_iff.mp ((Q i).high_iso h (Graph.Rep.isoAt e.symm _)),
    (d i).low_iff.mp ((Q i).low_iso k (Graph.Rep.isoAt e.symm _))⟩

lemma Bight.faithful (n : Bight P x) [α.Additive] (d : ∀ i, (P i).Display (Q i) α)
    (a b) : Function.Injective (α.map (X := x.obj a) (Y := x.obj b)) := by
  intro f g h
  obtain ⟨i,p,u,l⟩ := n a b
  exact sub_eq_zero.mp ((d i).short_zero u l (by rw [α.map_sub,h,sub_self]))

lemma Bight.noNeg (n : Bight P x) (a b) : D.NoNeg (x.obj a) (x.obj b) := by
  obtain ⟨i,p,u,l⟩ := n a b
  have low (k : ℤ) :
      (P i).Low (p+1+k) (D.triCat.shift (x.obj b) k) ↔ (P i).Low (p+1) (x.obj b) := by
    induction k using TriCat.shift_ind with
    | h => simp
    | step k =>
      rw [Int.cast_add, Int.cast_one, ← add_assoc, (P i).low_susp (D.triCat.susp_shift _ _)]
  rw [D.noNeg_shift]
  intro k hk
  have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have h := (P i).orth u ((P i).low_mono ((low k).mpr l) (by linarith))
  exact ⟨fun f g => (h f).trans (h g).symm⟩

open PIT

lemma ReadsRaw.lift {J : Type} {M : Machine J} {H : Hedge M} {v : Viewer M}
    [MoritaLaw] (h : Hinged H v)
    {x : H.grove.graph.Rep D.Obj} {y : H.grove.graph.Rep E.Obj}
    {j : Enh (cpx (Raw H v)) E} (r : ReadsRaw y j) (n : Bight Q y)
    {α : Enh D E} (d : ∀ i, (P i).Display (Q i) α.h) (e : x.post α.h ≅ y) :
    ∃ k : Enh (cpx (Raw H v)) D, ReadsRaw x k ∧ Nonempty (α.comp k ≅ j) := by
  have nx := n.pull d e
  have p : Etch.Verified.{0,0,0,0} (plate v x) := by
    intro a b _ f g eq
    exact nx.faithful d (index a) (index b) (eq _ _ _ _ (plateFits (e ≪≫ r.some.symm)))
  obtain ⟨k,rk⟩ := exists_read h nx.noNeg p
  exact ⟨k,rk,(rk.post e).unique h n.noNeg r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
