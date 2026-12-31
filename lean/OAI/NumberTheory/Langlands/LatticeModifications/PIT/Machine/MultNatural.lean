module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.MulLaw
import OAI.NumberTheory.Langlands.LatticeModifications.KnotNatural
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AbelBipro

/-! Naturality of wire multiplication against matrix whiskering. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine

open scoped Ac

section
variable {N C : Ac.{0}} [Tensor N] {F : AF N C} (A : Active F)
    {X X' X'' Y Y' Y'' Y''' : N}

private lemma test_wl (i : Mor X X') (j : Mor Y Y') (k : Mor X' X'') (l : Mor Y'' Y''')
    (f : Mor (F Y') (F Y'')) :
    F.map (i ⊗ₐ j) ≫ₐ A.wl X' f ≫ₐ F.map (k ⊗ₐ l) =
      F.map ((i ≫ₐ k) ▷ₐ Y) ≫ₐ A.wl X'' (F.map j ≫ₐ f ≫ₐ F.map l) := by
  rw [← wr_seq_wl k l, F.map_seq, ← Mor.seq_assoc (A.wl ..), A.wl_natural,
    Mor.seq_assoc, ← Mor.seq_assoc, ← F.map_seq, tMap_seq_tMap, Mor.seq_aid,
    ← wr_seq_wl _ j]
  simp only [F.map_seq, A.wl_seq, A.wl_passive, Mor.seq_assoc]

private lemma test_wr (i : Mor X X') (j : Mor Y Y') (k : Mor X' X'') (l : Mor Y'' Y''')
    (f : Mor (F Y') (F Y'')) :
    F.map (j ⊗ₐ i) ≫ₐ A.wr f X' ≫ₐ F.map (l ⊗ₐ k) =
      F.map (Y ◁ₐ (i ≫ₐ k)) ≫ₐ A.wr (F.map j ≫ₐ f ≫ₐ F.map l) X'' := by
  rw [← wl_seq_wr l k, F.map_seq, ← Mor.seq_assoc (A.wr ..), A.wr_natural,
    Mor.seq_assoc, ← Mor.seq_assoc, ← F.map_seq, tMap_seq_tMap, Mor.seq_aid,
    ← wl_seq_wr j]
  simp only [F.map_seq, A.wr_seq, A.wr_passive, Mor.seq_assoc]

end

variable {I : Type} (M : Machine I) (i : I) {p q r s : Pkt (M.N i) Grade}

lemma mult_square (f : Mat (M.R i) (M.bench i).A (p.mul q) (r.mul s))
    (t : Mor ((M.bench i).F (M.wire i p ⊗ₒ M.wire i q)) ((M.bench i).F (M.wire i r ⊗ₒ M.wire i s)))
    (h : ∀ a b c d,
      ((M.bench i).F.map (M.into i p a ⊗ₐ M.into i q b) ≫ₐ t ≫ₐ
        (M.bench i).F.map (M.off i r c ⊗ₐ M.off i s d)) ≫ₐ
        (M.bench i).F.map ((M.R i).knot (r.term c) (s.term d)) =
      (M.bench i).F.map ((M.R i).knot (p.term a) (q.term b)) ≫ₐ (f.at (a,b) (c,d)).eval) :
    t ≫ₐ (M.bench i).F.map (M.mult i r s) = (M.bench i).F.map (M.mult i p q) ≫ₐ M.fire i f := by
  apply ((M.bench i).F.mapBipro (M.wireBipro ..)).ext_in
  rintro ⟨c,d⟩
  apply ((M.bench i).F.mapBipro (M.pairData i p q)).ext_out
  rintro ⟨a,b⟩
  let v := (M.bench i).F.map (M.into i p a ⊗ₐ M.into i q b)
  let w := (M.bench i).F.map (M.off i (r.mul s) (c,d))
  change v ≫ₐ (_ ≫ₐ _) ≫ₐ w = v ≫ₐ (_ ≫ₐ _) ≫ₐ w
  unfold v w
  conv =>
    lhs
    rw [Mor.seq_assoc, ← (M.bench i).F.map_seq, M.mult_off, (M.bench i).F.map_seq,
      ← Mor.seq_assoc t, ← Mor.seq_assoc]
  conv =>
    rhs
    rw [Mor.seq_assoc, ← Mor.seq_assoc, ← (M.bench i).F.map_seq, M.into_mult, (M.bench i).F.map_seq,
      Mor.seq_assoc, M.fire_cell]
  exact h a b c d

lemma mult_wl (p : Pkt (M.N i) Grade) (f : Mat (M.R i) (M.bench i).A q r) :
    (M.bench i).A.wl (M.wire i p) (M.fire i f) ≫ₐ (M.bench i).F.map (M.mult i p r) =
      (M.bench i).F.map (M.mult i p q) ≫ₐ M.fire i (f.wl p) := by
  apply M.mult_square
  intro a b c d
  rw [test_wl, M.fire_cell]
  by_cases e : a = c
  · subst c
    rw [M.into_off, Mat.wl_same]
    simpa using Ent.knot_wl (p.term a) (f.at b d)
  · rw [M.into_off_ne i p e, Mat.wl_ne _ _ _ _ e]
    simp

lemma mult_wr (f : Mat (M.R i) (M.bench i).A q r) (p : Pkt (M.N i) Grade) :
    (M.bench i).A.wr (M.fire i f) (M.wire i p) ≫ₐ (M.bench i).F.map (M.mult i r p) =
      (M.bench i).F.map (M.mult i q p) ≫ₐ M.fire i (f.wr p) := by
  apply M.mult_square
  intro b a d c
  rw [test_wr, M.fire_cell]
  by_cases e : a = c
  · subst c
    rw [M.into_off, Mat.wr_same]
    simpa using Ent.knot_wr (f.at b d) (p.term a)
  · rw [M.into_off_ne i p e, Mat.wr_ne _ _ _ _ e]
    simp

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
