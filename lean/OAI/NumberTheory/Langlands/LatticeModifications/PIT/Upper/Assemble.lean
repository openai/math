module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
Packing a uniform-grade batch down to a single, within any particular sub-bank.
In particular, matching a pedestal to the unit.
-/

open Program Filter
open scoped Ac

section
variable {i : I} {G : Guard M} {r : Region M} {x y : Atom (M.N i) Grade}

lemma ofEq_zero (d : x.g = y.g) :
    Ent.ofEq (M.R i) (M.bench i).A d 0 = 0 := by
  rw [Ent.ofEq,Car.pure_zero,Car.regrade_zero]

lemma ofEq_sum (d : x.g = y.g) {J : Type} [Fintype J] (f : J → (M.bench i).Arr x.aux y.aux) :
    Ent.ofEq (M.R i) (M.bench i).A d (∑ j : J, f j) =
      ∑ j : J, Ent.ofEq _ _ d (f j) := by
  apply apply_sum_additive
  intro a b
  simp only [Ent.ofEq,Car.pure_add,Car.regrade_add]

lemma seals_single (h : G.SafeRank i) (k : (M.bench i).S.Bank (r i))
    (P : Pkt (M.N i) Grade)
    (d : ∀ j, (P.term j).g = y.g)
    (w : (M.bench i).rank y.aux = ∑ j, (M.bench i).rank (P.term j).aux) :
    ∃ (f : YMat M i P (.single y)), ∃ g, Seals G r i f g := by
  obtain ⟨a,b,s,t,left,off,right⟩ := h _ (fun j => (P.term j).aux) y.aux w _ k
  let f : YMat M i P (.single y) := fun j _ => Ent.ofEq _ _ (d j) (a j)
  let g : YMat M i (.single y) P := fun _ j => Ent.ofEq _ _ (d j).symm (b j)

  have left' (j k) : (f.seq g).at j k =
      Ent.ofEq _ _ ((d j).trans (d k).symm) (a j ≫ₐ b k) := by
    rw [Mat.seq_at]
    change (∑ _ : Unit, _) = _
    rw [Fintype.sum_unique]
    exact Ent.ofEq_seq _ _ (d j) (d k).symm _ _
  refine ⟨f,g,?_,?_,?_,?_⟩
  · exact fun j _ => .ofEq (d j) (s j).1 (s j).2
  · exact fun _ j => .ofEq (d j).symm (t j).1 (t j).2
  · refine Mat.eq_id _ (fun j => ?_) (fun j k m => ?_)
    · rw [left', left]; rfl
    · rw [left', off j k m, ofEq_zero]
  · apply Mat.ext
    rintro ⟨⟩ ⟨⟩
    rw [Mat.seq_at,Mat.id_same]
    change _ = Ent.ofEq _ _ (Eq.refl y.g) (aid _)
    rw [← right, ofEq_sum]
    exact Finset.sum_congr rfl fun j _ => Ent.ofEq_seq _ _ (d j).symm (d j) _ _

end

lemma bot_tag (l : Launch M D) : (l.board.obj ⊥).tag = 0 := by
  change level (⊥ : Vtx l.n) • l.fee = 0
  simp [level]

lemma pedestal (b : e.Basic) {l : Launch M D} (h : l.Local e) {r}
    (a : LocalZone e r) (k : BankZone e.st.U r) :
    Nonempty (Bridge r ((launch_runs b h).cube.obj ⊥) e.unit) := by
  refine bridge (bot_tag l) a ?_
  filter_upwards [b.guard,k,h.sound] with i g k s
  refine seals_single g.2 k _ (fun _ => s.1.bot) ?_
  change (M.bench i).rank (tUnit _) = ∑ _ : Unit, (M.bench i).rank (l.q i).ped
  simp [s.1.rank]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
