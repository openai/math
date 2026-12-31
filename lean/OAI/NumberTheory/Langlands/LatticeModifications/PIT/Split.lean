module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# Splitting packets at equal grade

Numerically compare *auxiliary* ranks. Obtain raw matrix maps, supported
on any given storage bank, exhibiting one packet as a retract of the other.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac
open Supply

theorem rank_isZero (B : Bench) {X} (h : IsZeroA X) : B.rank X = 0 := by
  have z : IsZeroA (bip X X) := by
    unfold IsZeroA
    rw [← bip.total, h.eq_from bip.inl, h.eq_from bip.inr, Mor.seq_zero, Mor.seq_zero, add_zero]
  exact (add_eq_left.mp ((B.rank_bip X X).symm.trans (B.rank_eq (B.F.iso (z.iso h)))))

theorem rank_bipro (B : Bench) {ι : Type} [Fintype ι] (X : ι → B.N) :
    B.rank (bipro X) = ∑ j, B.rank (X j) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro α β _ e ih X
    let := Fintype.ofEquiv β e.symm
    rw [← B.rank_eq (B.F.iso (bipro.reindex X e)), ih]
    exact Equiv.sum_comp e (fun j => B.rank (X j))
  · intro X; rw [rank_isZero B (bipro.isZero_of_empty X), Fintype.sum_empty]
  · intro α _ ih X
    rw [← B.rank_eq (B.F.iso (BiproData.option X (biproData _)).iso), Fintype.sum_option]
    exact (B.rank_bip _ (bipro _)).trans (congrArg _ (ih _))

namespace Straight

variable {B : Bench} (R : Graded B.N Grade) {d : Grade} {r : B.S.Region}
  {p q w : Pkt B.N Grade}

private theorem split_aux (hr : B.S.Bank r) {X Y} (h : B.rank X ≤ B.rank Y) :
    ∃ (f : B.Arr X Y) (g : B.Arr Y X),
      B.s.Supports r f ∧ B.s.Supports r g ∧ f ≫ₐ g = aid _ := by
  obtain ⟨Z,hZ⟩ := B.has_rank _ (sub_nonneg.mpr h)
  have e : B.rank (bip X Z) = B.rank Y := by
    rw [B.rank_bip, hZ, add_sub_cancel]
  obtain ⟨i,hi⟩ := B.iso_bank hr e
  refine ⟨B.F.map bip.inl ≫ₐ i.hom, i.inv ≫ₐ B.F.map bip.fst,
    (B.s.supports_passive _ _).seq hi, hi.inv.seq (B.s.supports_passive _ _), ?_⟩
  simp [← AF.map_seq]

private theorem ofEq_supports {x y : Atom B.N Grade} (e : x.g = y.g)
    {f} (hf : B.s.Supports r f) :
    B.s.Supports r (Ent.ofEq R B.A e f).arr := by
  have aux {X Y : B.N} {d d' : Grade} {g : Car R B.A d X Y} (h : B.s.Supports r g.arr)
      (e : d = d') : B.s.Supports r (g.regrade e).arr := by cases e; exact h
  exact aux (hf.seq (B.s.supports_passive _ _)) _

private abbrev trunk (p : Pkt B.N Grade) := bipro (fun j => (p.term j).aux)
private abbrev cord (p : Pkt B.N Grade) := (Cable.bp (fun j => (p.term j).aux)).map B.F

variable (hp : ∀ j, (p.term j).g = d) (hq : ∀ j, (q.term j).g = d)
  (hw : ∀ j, (w.term j).g = d)

private def matrix (f : B.Arr (trunk p) (trunk q)) : Mat R B.A p q :=
  fun j k => Ent.ofEq R _ ((hp j).trans (hq k).symm)
    ((cord p).incl j ≫ₐ f ≫ₐ (cord q).proj k)

private theorem seq (f : B.Arr (trunk p) (trunk q)) (g : B.Arr (trunk q) (trunk w)) :
    (matrix R hp hq f).seq (matrix R hq hw g) = matrix R hp hw (f ≫ₐ g) := by
  refine Mat.ext fun j l => ?_
  rw [Mat.seq_at]
  simp only [matrix, Mat.at, Ent.ofEq_seq]
  rw [← apply_sum_additive (Ent.ofEq R B.A ((hp j).trans (hw l).symm))]
  · congr 1
    conv_rhs =>
      rw [Mor.seq_assoc, ← Mor.aid_seq (g ≫ₐ _), ← (cord q).total, Mor.sum_seq,
        Mor.seq_sum, Mor.seq_sum]
    simp only [Mor.seq_assoc]
  · intro a b; rw [Ent.ofEq, Car.pure_add, Car.regrade_add]; rfl

private theorem id : matrix R hp hp (aid _) = Mat.id R B.A p := by
  refine Mat.eq_id _ (fun j => ?_) (fun j k ne => ?_)
  · rw [Mat.at, matrix, Mor.aid_seq, Cable.diag]; rfl
  · rw [Mat.at, matrix, Mor.aid_seq, Cable.off _ ne, Ent.ofEq, Car.pure_zero, Car.regrade_zero]

private theorem supports {f : B.Arr (trunk p) (trunk q)} (hf : B.s.Supports r f) (j k) :
    B.s.Supports r ((matrix R hp hq f).at j k).arr :=
  ofEq_supports R ((hp j).trans (hq k).symm)
    ((B.s.supports_passive _ _).seq (hf.seq (B.s.supports_passive _ _)))

include hp hq in
theorem split (hr : B.S.Bank r)
    (h : ∑ j, B.rank (p.term j).aux ≤ ∑ j, B.rank (q.term j).aux) :
    ∃ (f : Mat R B.A p q) (g : Mat R B.A q p),
      (∀ j k, B.s.Supports r (f.at j k).arr) ∧ (∀ j k, B.s.Supports r (g.at j k).arr) ∧
      f.seq g = Mat.id _ _ _ := by
  have hrk : B.rank (trunk p) ≤ B.rank (trunk q) :=
    by rw [trunk, trunk, rank_bipro, rank_bipro]; exact h
  obtain ⟨f,g,hf,hg,e⟩ := split_aux hr hrk
  exact ⟨_, _, supports R hp hq hf, supports R hq hp hg, by rw [seq, e, id]⟩

end Straight

theorem Straight.compare {I} {M : Machine I} {i}
    {p q : Pkt (M.N i) Grade} {r} (hr : (M.bench i).S.Bank r) {d : Grade}
    (hp : ∀ j, (p.term j).g = d) (hq : ∀ j, (q.term j).g = d) :
    ∃ f : Mat (M.R i) (M.bench i).A p q, HalfIso M i f ∧ Hands M i r f := by
  rcases le_total (heft M i p) (heft M i q) with h|h
  · obtain ⟨f,g,u,-,w⟩ := Straight.split (M.R i) hp hq hr h
    exact ⟨f, ⟨g, .inl w⟩, u⟩
  · obtain ⟨f,g,-,v,w⟩ := Straight.split (M.R i) hq hp hr h
    exact ⟨g, ⟨f, .inr w⟩, v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
