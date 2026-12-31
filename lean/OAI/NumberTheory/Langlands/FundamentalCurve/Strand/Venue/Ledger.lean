module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Seats
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Solid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeMap

/-! Subtract global length. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}


/-- A residual accounting. -/
structure Ledger (D : Venue L) (r : L.H.C → ℝ) : Prop extends D.Budgeted where
  size : IsBoundedSize r
  eqn (X) [IsTorsion X] : r X = L.H.deg X - ∫ x, (D.total x X).toReal ∂eta L

lemma realize_torsion (X : L.H.C) [IsTorsion X] : IsTorsion ((realizer L).c X) :=
  B.R.rk_eq_zero.mp (((fare_realizer L).rk _).trans (IsTorsion.rk_eq _))

variable [TotalOnKit B.R]

lemma Running.cell_total (P : D.Running) {V} (c : Cell V) (X) [IsTorsion X] :
    (∫⁻ x in V, D.total x X ∂eta L)
      = ENNReal.ofReal ((D.spot V).total ((realizer L).c X)) := by
  have := realize_torsion X
  rw [← P.imageLaw c,lintegral_map (P.meas_total X) (P.cont c).measurable]
  simp_rw [P.total_read c]
  exact (D.spot V).lintegral_raw _

variable [Grid L] [EvalPointKit B.R] [SlopeTensor B.R] [HavePointCore]
    {ι : Type} {V : ι → Set L.Pt}

lemma Plays.seats_coprime (P : D.Plays) (w : Seats V) :
    Pairwise (fun i j => (D.spot (V i)).Coprime (D.spot (V j))) :=
  fun _ _ n => P.coprime (w.cell _) (w.cell _) (w.disjoint n)

lemma Running.ledger_of (P : D.Running) (w : Seats V) :
    D.Ledger (fun X => residual (D.spot ∘ V) ((realizer L).c X)) := by
  let r (X) := residual (D.spot ∘ V) ((realizer L).c X)
  have s : IsBoundedSize r :=
    (isBoundedSize_residual (P.seats_coprime w)).compMap (realizer L).toMap
  have eq (X) [IsTorsion X] : 0 ≤ L.H.deg X - r X ∧
      (∫⁻ x, D.total x X ∂eta L) = ENNReal.ofReal (L.H.deg X - r X) := by
    have := realize_torsion X
    have nn (i) := (D.spot (V i)).isBoundedSize_total.nonneg ((realizer L).c X)
    unfold r Arith.residual
    rw [(show B.R.deg ((realizer L).c X) = L.H.deg X from (realizer L).deg_eq _), sub_sub_cancel, w.sum, lintegral_sum_measure]
    refine ⟨tsum_nonneg nn,?_⟩
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_tsum_of_nonneg nn (summable_total (P.seats_coprime w) _)]
    exact tsum_congr fun i => P.cell_total (w.cell i) X
  have b : D.Budgeted :=
    ⟨P,fun X _ => (eq X).2.trans_le
      (ENNReal.ofReal_le_ofReal (sub_le_self _ (s.nonneg X)))⟩
  refine ⟨b,s,?_⟩
  intro X _
  rw [b.total_integral,(eq X).2,ENNReal.toReal_ofReal (eq X).1,sub_sub_cancel]

lemma Running.ledger (P : D.Running) : ∃ r, D.Ledger r := by
  obtain ⟨ι,V,w⟩ := seats L
  exact ⟨_,P.ledger_of w⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
