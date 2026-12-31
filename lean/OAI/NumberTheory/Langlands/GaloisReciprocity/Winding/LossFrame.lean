module

public import OAI.NumberTheory.Langlands.ScorePieceRead
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
public import OAI.NumberTheory.Langlands.PrismRead

/-!
# Loss frame on a band

Basic rules for score pieces with ages in a fixed box. Packaged using
capture of the scalar full-age tuple and a prism and reading rule.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price _root_.MeasureTheory

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : Arith} [R.Coherent] {v : R.Place} {b : ℝ}

structure LossFrame (s : Arith.Specialization v) (len : R.C → ℝ)
    (X Y : R.Bundle) (r w : ℝ) (P : Profile G → X.Cut)
    (I : FBand b) (c : G → ℝ) (d : PosReal) : Prop extends IsSlots X r w P where
  prism : s.Prismatic len
  reader : s.ReadPair len X Y
  fits : (coat I c).mass ≤ w
  cap : s.Captured len d X (fun i => P (stamps I c i))

namespace LossFrame

variable {s : Arith.Specialization v} {len : R.C → ℝ} {X Y : R.Bundle}
    {r w : ℝ} {P : Profile G → X.Cut} {I : FBand b} {c : G → ℝ} {d : PosReal}
    (h : LossFrame s len X Y r w P I c d)

include h

lemma cap_mono {a : G → ℝ} (ha : a ≤ c) :
    s.Captured len d X (fun i => P (stamps I a i)) :=
  h.prism.captured_mono h.cap ((stamps_fits h.fits).indep h.toIsSlots)
    fun i => h.mono (monotone_stamp I i (ha i))

lemma captured {A : G → Score Y.Cut} (hA : ∀ i, A i ≤ .constant (c i)) :
    s.Captured len d (X.tensor Y) (scorePieces X Y P I A) :=
  h.prism.captured_mono (h.reader.captured_left h.cap)
    ((Sb.pair X.gen Y.gen).leftHom.map_indep ((stamps_fits h.fits).indep h.toIsSlots))
    fun i => scorePiece_le_left h.toIsSlots I i (hA i)

lemma proper {A : G → Score Y.Cut} (hA : ∀ i, A i ≤ .constant (c i)) :
    s.ProperLoss len (X.tensor Y) (scorePieces X Y P I A) :=
  ⟨indep_scorePieces h.toIsSlots h.fits hA,(h.captured hA).finite⟩

lemma loss_const (a : G → ℝ) :
    s.lossAt len (X.tensor Y) (scorePieces X Y P I (fun i => .constant (a i))) =
      Y.rank * s.lossAt len X (fun i => P (stamps I a i)) := by
  rw [← h.reader.loss_left]
  exact congrArg _ (funext fun i => scorePiece_constant h.toIsSlots I i (a i))

lemma noOverlap (i : G) {a b : Score Y.Cut} (ha : Y.ClearRay a) (hb : Y.ClearRay b) :
    s.NoOverlap len (X.tensor Y) (scorePiece X Y P I i a) (scorePiece X Y P I i b) := by
  apply (h.reader.read (ha.pairGrid hb h.reader.neutral)).noOverlap h.prism
    (reads_scorePiece h.toIsSlots I i (a.realizes_fst b))
    (reads_scorePiece h.toIsSlots I i (a.realizes_snd b))
  refine .of_forall fun p => ?_
  rcases le_total p.1 p.2 with hp|hp
  · exact h.prism.noOverlap_of_le (h.mono (monotone_stamp I i hp))
  · exact (h.prism.noOverlap_of_le (h.mono (monotone_stamp I i hp))).symm

variable {A : G → Score Y.Cut}
    {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω Y.Cut} (hD : Y.ClearGrid D)
    {f : Ω → G → ℝ} (hf : ∀ i, D.Realizes (A i) (fun ω => f ω i))
    (hA : ∀ i, A i ≤ .constant (c i))

include hf hA

lemma cap_ae :
    ∀ᵐ ω ∂D.law, s.Captured len d X (fun i => P (stamps I (f ω) i)) := by
  have hb (i) : ∀ᵐ ω ∂D.law, f ω i ≤ c i :=
    ((hf i).le_iff (D.realizes_constant _)).mp (hA i)
  exact (ae_all_iff.mpr hb).mono fun _ hb => h.cap_mono hb

include hD

lemma loss_integrable :
    Integrable (fun ω => s.lossAt len X (fun i => P (stamps I (f ω) i))) D.law :=
  (h.reader.read hD).integrable (fun i => reads_scorePiece h.toIsSlots I i (hf i)) (h.cap_ae hf hA)

lemma loss_read :
    s.lossAt len (X.tensor Y) (scorePieces X Y P I A) =
      ∫ ω, s.lossAt len X (fun i => P (stamps I (f ω) i)) ∂D.law :=
  (h.reader.read hD).loss (fun i => reads_scorePiece h.toIsSlots I i (hf i)) (h.cap_ae hf hA)

end LossFrame

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
