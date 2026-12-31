module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Running
import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Focus

/-! Select measurable part of cell (up to small error) by a bundle
quotient with high/low relative trace on a short interval. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter _root_.Topology

variable [Grid L] {V : Set L.Pt}

lemma Plays.compact_in (P : D.Plays) (c : Cell V)
    {E : Set L.Pt} (h : MeasurableSet E) (s : E ⊆ V)
    {δ : ℝ} (d : 0 < δ) :
    ∃ K ⊆ E, IsCompact K ∧ (eta L).real (E \ K) ≤ δ := by
  have : ((eta L).restrict V).InnerRegular := by
    rw [← P.imageLaw c]
    change ((D.spot V).rawLaw.map _).InnerRegular
    exact .map_of_continuous (P.cont c)
  have f : ((eta L).restrict V) E ≠ ∞ := by
    rw [Measure.restrict_apply h]
    exact ((measure_mono inter_subset_right).trans_lt c.finite).ne
  obtain ⟨K,k,g,w⟩ := h.exists_isCompact_sdiff_lt f (ENNReal.ofReal_pos.mpr d).ne'
  rw [Measure.restrict_apply (h.diff g.measurableSet),
    inter_eq_self_of_subset_left (sdiff_subset.trans s)] at w
  exact ⟨K,k,g,(ENNReal.toReal_mono ENNReal.ofReal_ne_top w.le).trans_eq
    (ENNReal.toReal_ofReal d.le)⟩

variable [SlopeTensor B.R]

omit [Grid L] in
lemma trace_bounds (D : Venue L) (M) (x) {s : ℝ} (hs : 0 ≤ s) :
    D.slope x M s * s ≤ D.trace x M s ∧ D.trace x M s ≤ D.slope x M 0 * s := by
  have k := (D.eye x).trace_sub_bounds ((realizer L).c M) le_rfl hs
  rw [(D.eye x).trace_of_nonpos _ le_rfl,sub_zero,sub_zero] at k
  exact k

lemma Running.high_short (P : D.Running) (M)
    {K : Set L.Pt} (k : IsCompact K)
    {r : ℝ} (h : ∀ x ∈ K, r < x M) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x ∈ K, r*s ≤ D.trace x M s := by
  have e : IsOpen {p : L.Pt × ℝ | r < D.slope p.1 M p.2} :=
    (slope_lsc P.toPlays P.toReads M).isOpen_preimage _
  obtain ⟨_,_,_,o,i,j,u⟩ := generalized_tube_lemma k (isCompact_singleton (x := (0:ℝ))) e
    (by rintro ⟨x,s⟩ ⟨hx,(rfl: s=0)⟩; exact (h x hx).trans_eq (P.at_zero _ _).symm)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds (j rfl)),self_mem_nhdsWithin] with s hs sp
  intro x hx
  have b : r < D.slope x M s := @u (x,s) ⟨i hx,hs⟩
  have sn := (show 0 < s from sp).le
  exact (mul_le_mul_of_nonneg_right b.le sn).trans (D.trace_bounds M x sn).1

lemma Running.stencil [B.Valid] [T.Valid] [HaveSpectrum]
    (P : D.Running) (c : Cell V)
    {E : Set L.Pt} (m : MeasurableSet E) (i : E ⊆ V) {δ : ℝ} (hd : 0 < δ) :
    ∃ (W : Set L.Pt) (A : L.H.Bundle) (F : Sb A.obj), 0 < A.rank ∧
      MeasurableSet W ∧ W ⊆ V ∧ (eta L).real W ≤ δ ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ),
        (∀ x ∈ E \ W, (1-δ)*s ≤ D.trace x F.quot s / A.rank) ∧
        (∀ x ∈ (V \ E) \ W, D.trace x F.quot s / A.rank ≤ δ*s) := by
  obtain ⟨K,ik,k,e⟩ := P.compact_in c m i (half_pos hd)
  obtain ⟨H,ih,h,d⟩ := P.compact_in c (c.measurable.diff m) sdiff_subset (half_pos hd)
  obtain ⟨A,F,p,onK,onH⟩ := separates k h
    (disjoint_left.mpr (fun _ x y => (ih y).2 (ik x))) (half_pos hd)
  have uk : E \ K ⊆ V := sdiff_subset.trans i
  have uh : (V \ E) \ H ⊆ V := sdiff_subset.trans sdiff_subset
  refine ⟨(E \ K) ∪ ((V \ E) \ H),A,F,p,
    (m.diff k.measurableSet).union ((c.measurable.diff m).diff h.measurableSet),
    union_subset uk uh, ?_, ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    linarith
  · have short := P.high_short F.quot k (r := (1-δ)*A.rank)
      (fun x hx => (mul_lt_mul_of_pos_right (by linarith) p).trans_le (onK x hx))
    filter_upwards [short,self_mem_nhdsWithin] with s hs sp
    have sn := (show 0 < s from sp).le
    constructor
    · rintro x ⟨hx,g⟩
      rw [le_div_iff₀ p,mul_right_comm]
      exact hs x (Classical.byContradiction (fun hn => g (.inl ⟨hx,hn⟩)))
    · rintro x ⟨hx,g⟩
      rw [div_le_iff₀ p,mul_right_comm]
      refine (D.trace_bounds _ x sn).2.trans (mul_le_mul_of_nonneg_right ?_ sn)
      rw [P.at_zero]
      exact (onH x (Classical.byContradiction (fun hn => g (.inr ⟨hx,hn⟩)))).trans
        (mul_le_mul_of_nonneg_right (by linarith) p.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
