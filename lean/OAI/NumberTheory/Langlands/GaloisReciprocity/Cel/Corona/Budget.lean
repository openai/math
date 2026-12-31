module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Selector
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Upper

/-!
# The energy theorem, relative to a preliminary Corona
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

open Analysis.Langlands

variable (s : Corona L) {F G : Score L}


lemma test_grid (hf : Sunny F) (hp : s.price F ≠ ∞) {Y} (h : RealGrid Y) :
    0 ≤ s.fee F + s.ratio Y Y + 2*s.ratio (sample F) Y := by
  obtain ⟨u,k⟩ := s.attain h
  exact ge_of_tendsto ((tendsto_const_nhds.add k.q).add
    ((ratio_tends (s.calm_sample F) k.quiet).const_mul 2)) <|
      Eventually.of_forall fun n => s.test hf hp (k.sunny n) (k.fine n)

lemma partial_bound (hf : Sunny F) (hp : s.price F ≠ ∞) (T : Finset (Spot L)) :
    ∑ p ∈ T, s.atom (sample F) (sample F) p ≤ s.fee F := by
  let U := T ∪ T.image mate
  let Y (p) := if p ∈ U then -mark p F else 0
  have hu (p) : mate p ∈ U ↔ p ∈ U := by
    simp [U,mate_swap,or_comm]
  have h : RealGrid Y := by
    refine ⟨U.finite_toSet.subset (fun p h => ?_),fun p => ?_,fun p => ?_⟩
    · exact of_not_not fun e => h (ite_eq_right e)
    · unfold Y; split <;> simp
    · have he := mark_mate F p
      rw [hf.fixed] at he
      by_cases e : p ∈ U <;> simp [Y,hu,e,he]
  let a := s.atom (sample F) (sample F)
  have e (Z) : s.ratio Z Y = ∑ p ∈ U, s.atom Z Y p :=
    tsum_eq_sum fun p hp => by simp [atom,Y,hp]
  have e1 : s.ratio Y Y = ∑ p ∈ U, a p := by
    rw [e]
    exact Finset.sum_congr rfl fun p hp => by simp [a,atom_diag,Y,hp,sample_eq]
  have e2 : s.ratio (sample F) Y = -(∑ p ∈ U, a p) := by
    rw [e,←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp => by simp [a,atom,Y,hp,sample_eq]
  have hc := s.test_grid hf hp h
  rw [e1,e2] at hc
  refine le_trans (b := ∑ p ∈ U, a p) ?_ (by linarith)
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => s.atom_pos _ _)

/-- §25.1 Energy, including possibly infinite sums. -/
theorem exact_price (hf : Sunny F) : s.price F = s.Q F := by
  refine (s.upper hf).antisymm ?_
  by_cases h : s.price F = ∞
  · simp [h]
  rw [Q,scale,ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => s.atom_pos _ _)]
  exact (ENNReal.ofReal_le_ofReal (s.partial_bound hf h T)).trans ENNReal.ofReal_toReal_le

lemma exact_fee (hf : Sunny F) (h : Fine F) : s.fee F = s.q F := by
  rw [Oxide.fee,s.exact_price hf,s.Q_eq h,ENNReal.toReal_ofReal (s.q_pos _)]

theorem energy (F) (h : IsSignal F) (hl : Reads L.label F) (hf : 0 ≤ F) :
    s.E F = charge s.m (tiles (tint F)) :=
  (s.exact_price (sunny_rich h hl hf)).trans (s.Q_charge _)

theorem product_grid {Y Z} (h : RealGrid Y) (k : RealGrid Z) :
    s.ratio (Y*Z) (Y*Z) ≤ s.ratio Y Y * s.ratio Z Z := by
  obtain ⟨u,i⟩ := s.attain h
  obtain ⟨v,j⟩ := s.attain k
  have ij := i.mul j
  refine le_of_tendsto_of_tendsto' ij.q (i.q.mul j.q) fun n => ?_
  have hx := i.sunny n
  have hy := j.sunny n
  rw [←s.exact_fee (hx.mul hy) (ij.fine n), ←s.exact_fee hx (i.fine n),
    ←s.exact_fee hy (j.fine n)]
  exact s.fee_mul hx hy (s.fin hx (i.fine n)) (s.fin hy (j.fine n))

theorem product {Y Z : Tiles L} (hh : TileSet Y) (kk : TileSet Z) :
    charge s.m (tileMul Y Z) ≤ charge s.m Y * charge s.m Z := by
  obtain ⟨Y,h,rfl⟩ := hh.real
  obtain ⟨Z,k,rfl⟩ := kk.real
  rw [←unroll_mul,←scale_charge,←scale_charge,←scale_charge,
    s.scale_grid (h.mul k), s.scale_grid h,s.scale_grid k,←ENNReal.ofReal_mul (s.ratio_pos Y)]
  exact ENNReal.ofReal_le_ofReal (s.product_grid h k)

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
