module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.LossFrame

/-!
# Rank and overlap formulas for pieces with a fixed marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price ProbabilityTheory _root_.MeasureTheory

variable {R : Arith} [R.Coherent] {G : Type} [Group G] [Fintype G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {X Y : R.Bundle} {b w : ℝ}
    {P : Profile G → X.Cut} (hs : IsSlots X 1 w P)
    {I : FBand b} {i : G}
    {m : Score2 Y.Cut} {f g : ℝ → ℝ}

include hs

lemma piece_mono (h : f ≤ g) :
    piece X Y P I i f m ≤ piece X Y P I i g m :=
  IndepPair.wound_mono _ (fun t => hs.mono (monotone_stamp I i (h t))) le_rfl

lemma piece_inf (hf : Monotone f) (hg : Monotone g) :
    piece X Y P I i f m ⊓ piece X Y P I i g m = piece X Y P I i (f ⊓ g) m := by
  rw [piece_eq_scorePiece hs I i hf, piece_eq_scorePiece hs I i hg,
      piece_eq_scorePiece hs I i (hf.inf hg), ← scorePiece_inf hs]
  have h := m.toScore.realizes
  exact congrArg _ ((((h.map f hf).inf (h.map g hg)).eq_iff
    (h.map _ (hf.inf hg))).mpr .rfl)

lemma piece_sup (hf : Monotone f) (hg : Monotone g) :
    piece X Y P I i f m ⊔ piece X Y P I i g m = piece X Y P I i (f ⊔ g) m := by
  rw [piece_eq_scorePiece hs I i hf, piece_eq_scorePiece hs I i hg,
      piece_eq_scorePiece hs I i (hf.sup hg), ← scorePiece_sup]
  have h := m.toScore.realizes
  exact congrArg _ ((((h.map f hf).sup (h.map g hg)).eq_iff
    (h.map _ (hf.sup hg))).mpr .rfl)

lemma rk_piece {a} (hw : (stamp I i a).mass ≤ w)
    (hf : Monotone f) (hb : ∀ t, f t ∈ Set.Icc 0 a) :
    rk (piece X Y P I i f m) = (I.len / Nat.card G) * ∫ t, f t ∂m.toScore.law := by
  have h := m.toScore.realizes.map f hf
  rw [piece_eq_scorePiece hs I i hf, rk_scorePiece hs hw ((h.inRange_iff ..).mpr (.of_forall hb)),
      one_mul,h.mean]
  rfl

lemma piece_noOverlap {u : R.Place} {s : Arith.Specialization u} {len : R.C → ℝ}
    (hp : s.Prismatic len) (hr : s.ReadPair len X Y)
    (hm : Y.ClearRay m.toScore) (hf : Monotone f) (hg : Monotone g) :
    s.NoOverlap len (X.tensor Y) (piece X Y P I i f m) (piece X Y P I i g m) := by
  have h := m.toScore.realizes
  rw [piece_eq_scorePiece hs I i hf, piece_eq_scorePiece hs I i hg]
  apply (hr.read (hm.grid hr.neutral)).noOverlap hp
    (reads_scorePiece hs I i (h.map f hf)) (reads_scorePiece hs I i (h.map g hg))
  refine .of_forall fun x => ?_
  rcases le_total (f x) (g x) with he|he
  · exact hp.noOverlap_of_le (hs.mono (monotone_stamp I i he))
  · exact (hp.noOverlap_of_le (hs.mono (monotone_stamp I i he))).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
