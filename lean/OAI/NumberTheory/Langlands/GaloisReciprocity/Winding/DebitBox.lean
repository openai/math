module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Dial
public import OAI.NumberTheory.Langlands.ScorePieceRead
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Debit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ReadBox

/-!
# A continuous scalar debit suffices

On an age box where the scalar slot coat fits and is rational with
continuous debit, clear dials bear finite costs. When on a common
clear grid, their joint debit is at most the expected scalar debit.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price _root_.MeasureTheory

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : Arith} [R.Coherent] {b : ℝ}

structure DebitBox (X : R.Bundle) (r w : ℝ) (P : Profile G → X.Cut)
    (I : FBand b) (c : G → ℝ) : Prop extends IsSlots X r w P where
  nonneg : 0 ≤ c
  fits : (coat I c).mass ≤ w
  rational (a) : a ∈ Set.Icc 0 c → X.Rational (P (coat I a))
  continuous : ContinuousOn (fun a => X.debit (P (coat I a))) (Set.Icc 0 c)

lemma box_integrable {ι Ω : Type*} [Finite ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {c : ι → ℝ} {f : Ω → ι → ℝ} {b : (ι → ℝ) → ℝ}
    (hb : ContinuousOn b (Set.Icc 0 c)) (hf : Measurable f)
    (h : ∀ᵐ ω ∂μ, f ω ∈ Set.Icc 0 c) : Integrable (fun ω => b (f ω)) μ := by
  classical
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  refine Integrable.of_bound ?_ C (h.mono fun _ hw => hC _ hw)
  exact (((hb.measurable_piecewise (g := fun _ => 0) continuousOn_const
    measurableSet_Icc).comp hf).aestronglyMeasurable).congr
    (h.mono fun _ hw => Set.piecewise_eq_of_mem _ _ _ hw)

namespace DebitBox

variable {X Y : R.Bundle} {r w : ℝ} {P : Profile G → X.Cut}
    {I : FBand b} {c a : G → ℝ} (h : DebitBox X r w P I c)
    {A : G → Score Y.Cut}

include h

omit [R.Coherent] in
lemma fits_of_le (ha : a ≤ c) : (coat I a).mass ≤ w :=
  (Profile.mass_le_mass (coat_le_coat le_rfl ha)).trans h.fits

lemma debit_le (hA : Dial Y c A)
    {Ω : Type} [Preorder Ω] [MeasurableSpace Ω]
    {D : Grid Ω Y.Cut} (hD : Y.ClearGrid D)
    {f : Ω → G → ℝ} (hf : Shows D A f) :
    (X.tensor Y).Rational (⨆ i, scorePieces X Y P I A i) ∧
    (X.tensor Y).debit (⨆ i, scorePieces X Y P I A i) ≤
      ∫ ω, X.debit (P (coat I (f ω))) ∂D.law := by
  exact hD.debit_read_le (F := fun a => P (coat I a))
    (fun _ _ ha => h.mono (coat_le_coat le_rfl ha))
    (h.continuous_slot.comp (continuous_coat I)).continuousOn h.rational h.continuous
    hf.meas hf.mono (hA.ae_box hf)
    (reads_scorePieces h.toIsSlots h.fits hf hA.range)

lemma debit_still (hy : Y.Neutral) (ha : a ∈ Set.Icc 0 c) :
    (X.tensor Y).debit (⨆ i, scorePieces X Y P I (still a) i) =
      Y.rank * X.debit (P (coat I a)) := by
  obtain ⟨D,hD⟩ := hy.exists_clearGrid
  unfold still
  rw [iSup_scorePieces_constant h.toIsSlots (h.fits_of_le ha.2)]
  change (X.tensor Y).debit ((X.reader Y D).left _) = _
  rw [← RectReader.rect_univ, hD.debit_rect (h.rational _ ha) .univ,
    Arith.Bundle.grid_mass, mul_comm]

lemma rational_piece (hy : Y.Neutral) (hA : Dial Y c A) (i : G) :
    (X.tensor Y).Rational (scorePieces X Y P I A i) := by
  classical
  let B := swapIn (still 0) A {i}
  have hB : Dial Y c B := (dial_still hy ⟨le_rfl,h.nonneg⟩).swap hA _
  have hr := (h.debit_le hB ((hA.clear i).grid hy)
    (shows_isolated (f := fun x _ => x) 0 i (A i).realizes)).1
  have he : (⨆ j, scorePieces X Y P I B j) = scorePieces X Y P I A i := by
    have hi : scorePieces X Y P I B i = scorePieces X Y P I A i := by simp [B,scorePieces,swapIn]
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i hi.ge)
    rcases eq_or_ne j i with rfl|hj
    · exact hi.le
    · exact (scorePiece_bot h.toIsSlots _ _ (by simp [B,swapIn,hj,still])).trans_le bot_le
  rwa [he] at hr

lemma rational_join (hy : Y.Neutral) (hA : Dial Y c A) :
    (X.tensor Y).Rational (⨆ i, scorePieces X Y P I A i) :=
  Arith.Bundle.rational_iSup_finite (h.rational_piece hy hA)

end DebitBox

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
