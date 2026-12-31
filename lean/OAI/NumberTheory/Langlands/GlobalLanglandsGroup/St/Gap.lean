module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.St.Transfer
public import OAI.NumberTheory.Langlands.BZ.RankTwo
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.Iw2.Jacquet

/-!
# Gap in rank two

A tempered unitary representation violating the quadratic constraint on the
operator U on Iwahori invariants must be a twist of Steinberg.
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.St

open Langlands

open Langlands.BZ Langlands.Iw2

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [Classification K]

private lemma high (x : Irr K) (s : Seg K) (hs : x.blocks = {s}) (hh : s.ht = 1)
    (hr : s.toLetter.rank = 1) (ht : x.Tempered) :
    ∃ χ : LocalChar K, χ.IsUnitary ∧ x.central = χ ^ 2 ∧ x.twist χ⁻¹ = st₂ K := by
  let χ := s.toLetter.toIrr.central
  have e : s.toLetter = Letter.ofChar χ := (Letter.ofChar_central hr).symm
  refine ⟨χ, (s.toLetter.tempered_iff.mpr (ht s (by simp [hs]))).central_isUnitary, ?_, ?_⟩
  · rw [Irr.central_eq_support, ← Irr.expand_blocks, hs, expand_singleton,
      show (↑s.letters : Multiset _) = s.letter 0 ::ₘ s.letter 1 ::ₘ 0 by
        rw [Seg.letters, hh]; rfl]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one,
      Seg.letter, Letter.toIrr_shift, Irr.central_nu, Letter.rank_toIrr, hr, pow_one]
    rw [mul_mul_mul_comm, ← LocalChar.normPow_add, hh]
    norm_num [χ, sq]
  · rw [(x.blocks_eq_singleton_iff s).mp hs, Seg.twist_st, st₂]
    suffices s.twist χ⁻¹ = stSeg K by rw [this]
    apply Seg.ext _ hh
    rw [Seg.toLetter_twist, e, Letter.twist_ofChar, mul_inv_cancel, Letter.ofChar_one]
    rfl

omit [Classification K] in
private lemma quad_cusp (π : SmRep (MGL 2 K)) (h : Cuspidal π) : Quad π.ρ := by
  apply quad_of_subsingleton
  constructor
  intro x y
  apply sub_eq_zero.mp
  obtain ⟨v, e⟩ := jacquetProj_surjective 1 1 rfl π (x - y)
  rw [← e]
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  have ev := h 1 1 rfl one_pos one_pos (L.comp (jacquetProj 1 1 rfl π))
    (fun u hu w ↦ congrArg L (jacquetProj_unipotent 1 1 rfl π hu w))
  exact DFunLike.congr_fun ev v

open Polynomial in
private lemma quad_pair [RankTwo K] (π : SmRep (MGL 2 K)) (h : π.Irred)
    (x y : Letter K) (hx : x.exp = 0) (hy : y.exp = 0)
    (hs : (Irr.ofRep π).support = {x, y}) : Quad π.ρ := by
  let u := uniformizer K
  apply quad_of_jacquet π _ _ ((y.tempered_iff.mpr hy).central_isUnitary u)
    ((x.tempered_iff.mpr hx).central_isUnitary u)
  have e := RankTwo.jacquet_two_quadratic h hs u
  rw [map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C] at e
  intro z
  rw [d, map_one]
  exact sub_eq_zero.mp (DFunLike.congr_fun e z)

omit [LocalFld K] [IsUltrametricDist K] [Classification K] in
private lemma height (s : Seg K) : s.ht + 1 ≤ s.rank :=
  Nat.le_mul_of_pos_right _ s.toLetter.pos

variable (K) in
theorem localGap [RankTwo K] [HasNonarchAdmissibility] : LocalGap K := by
  intro σ ht nq
  let x := σ.toIrr
  have rk : x.rank = 2 := σ.rank_toIrr
  have r := x.sum_blocks_rank.trans rk
  have c := x.card_blocks_le.trans rk.le
  rcases (show x.blocks.card = 0 ∨ x.blocks.card = 1 ∨ x.blocks.card = 2 by omega) with h|h|h
  · simp [Multiset.card_eq_zero.mp h] at r
  · obtain ⟨s, e⟩ := Multiset.card_eq_one.mp h
    simp only [e, Multiset.map_singleton, Multiset.sum_singleton] at r
    rcases show s.ht = 0 ∨ s.ht = 1 by have := height s; omega with hh|hh
    · exfalso
      apply nq
      apply quad_of_sm
      apply quad_cusp
      apply σ.rep_toIrr.bz_cuspidal_iff.mp
      apply (Irr.cuspidal_iff_card_support (by omega : 0 < x.rank)).mpr
      rw [← Irr.expand_blocks, e, expand_singleton]
      simp [hh]
    · apply high x s e hh _ ht
      rw [Seg.rank, hh] at r
      change s.base.rank = 1
      omega
  · obtain ⟨s, t, e⟩ := Multiset.card_eq_two.mp h
    change x.blocks = s ::ₘ {t} at e
    rw [e, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton] at r
    have z : s.ht = 0 ∧ t.ht = 0 := by have := height s; have := height t; omega
    exfalso
    apply nq
    apply quad_of_sm
    apply quad_pair _ σ.sm_irred s.toLetter t.toLetter
    · exact ht s (e.symm ▸ Multiset.mem_cons_self ..)
    · exact ht t (show t ∈ x.blocks by simp [e])
    · change x.support = _
      rw [← Irr.expand_blocks]
      have e' : x.blocks = ({s.toLetter, t.toLetter} : Multiset _).map Letter.toSeg := by
        rw [show ({s.toLetter, t.toLetter} : Multiset _) = s.toLetter ::ₘ {t.toLetter} from rfl,
          Multiset.map_cons, Multiset.map_singleton, Seg.toSeg_toLetter_iff.mpr z.1,
          Seg.toSeg_toLetter_iff.mpr z.2, e]
      rw [e', expand_map_toSeg]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.St
