module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Frames
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
public import OAI.NumberTheory.Langlands.SpCylAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slab
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# A single period

Application of P1 period exactness at large widths:
specialization = actual for all slots on an arc.
Consequences include directness on disjoint locations
and large-step radix vanishing on high-frequency locations.
We also record translations scalar to coefficient.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections Filter _root_.MeasureTheory OrderDual

variable {R : Arith} {K : Sky} {S : Seat R K}
variable {p : Nat.Primes} {F G : Profile K.G} {v w a b : ℝ}

namespace Station
variable (h : S.Station p) (C : R.Bundle)
include h

private lemma scalar (w a b F) :
    (S.aper C w p a b F).ofDual =
      (S.P.place p).lft a b (S.t.T w) C (S.l.spKernel p w a b F) := by
  have := h.spec
  unfold aper sp slot
  rw [ofDual_toDual, ofDual_toDual, ← Sb.tensor_top]
  exact (S.P.spec p).sp_lft ..

private lemma scalar_lens (w a b F G) :
    (S.lens C w p a b F G).ofDual =
      (S.P.place p).lft a b (S.t.T w) C (S.l.spKernel p w a b F ⊔ S.l.spKernel p w a b G) := by
  rw [lens, ofDual_inf, h.scalar, h.scalar, Arith.Place.lft_sup]

private lemma scalar_rad (k : (S.t.radTR p p v w a b).range ≤ S.l.spKernel p w a b F) :
    S.radWin C p v w p a b (S.aper C w p a b F) = ⊥ := by
  have t : (S.P.reduce p a b).map (S.radix C p v w) =
      (S.P.place p).lftMap (S.t.T v) C (S.t.T w) (S.t.radTR p p v w a b) :=
    ((S.P.place p).lftMap_reduce ..).symm
  have r : (S.t.radTR p p v w a b).pull (S.l.spKernel p w a b F) = ⊤ :=
    top_unique (Mor.push_le_iff.mp (by rw [Mor.push_top]; exact k))
  rw [radWin, t, h.scalar, Arith.Place.lftMap_pull, r, Arith.Place.lft_top, toDual_top]

variable [Arith.SpCylAPI]

lemma scalar_length (w a b F G) (e : S.P.Eval p) :
    e.elength (S.lens C w p a b F G) =
      e.gap ⊤ (S.l.spKernel p w a b F ⊔ S.l.spKernel p w a b G) * C.rank := by
  have := h.spec
  rw [e.elength_eq_gap, h.scalar_lens, mul_comm,
    ← (Arith.SpCylAPI.family (S.P.spec p) a b C (S.t.T w)).right.gap_row, Arith.Place.lft_top]

lemma ele_of_scalar {e : S.P.Eval p}
    (k : e.gap (S.l.spKernel p w a b G) (S.l.spKernel p w a b F) = 0) :
    e.ele (S.aper C w p a b F) (S.aper C w p a b G) := by
  have := h.spec
  rw [e.ele_iff, h.scalar, h.scalar,
    (Arith.SpCylAPI.family (S.P.spec p) a b C (S.t.T w)).right.gap_row, k, mul_zero]

end Station

open Profile

lemma Arc.slab (h : Arc K p F) :
    ∃ x y c, y - x < logPrime p ∧ 0 ≤ c ∧ F.toFun ≤ᵐ[K.κ] Profile.slab x y c := by
  obtain ⟨lo, y, len, h⟩ := h
  obtain ⟨x, hx, lt⟩ := exists_between (show y - logPrime p < lo by linarith)
  obtain ⟨c, hc⟩ := F.bdd
  refine ⟨x,y,max c 0, by linarith,le_max_right .., ?_⟩
  change ∀ᵐ z ∂K.κ, F z ≠ 0 → _ at h
  filter_upwards [h] with z hz
  by_cases u : F z = 0
  · exact u.trans_le (Profile.nonneg ..)
  rw [bar_mem _ _ (show z ∈ TimeGroup.rect x y Set.univ from
    ⟨⟨lt.trans_le (hz u).1,(hz u).2⟩,Set.mem_univ _⟩)]
  exact (((le_abs_self _).trans (hc z)).trans (le_max_left ..)).trans (le_max_left ..)

lemma Valid.atPrime (s : S.Valid) (hp : p ∈ S.m.retained) : S.l.ValidAt p (S.m.h p) :=
  ⟨s.phase.tape, s.phase.label, s.phase.subset hp, s.phase.localAt hp⟩

structure Vivid (S : Seat R K) (p : Nat.Primes) (F : Profile K.G) (D w : ℝ) : Prop where
  actual (a b : ℝ) : S.l.spKernel p w a b F = S.l.actual p w a b F
  apart {G H : Profile K.G} (hg : G.toFun ≤ᵐ[K.κ] F) (hh : H.toFun ≤ᵐ[K.κ] F)
      (hd : ∀ᵐ z ∂K.κ, G z = 0 ∨ H z = 0) (C) (a b : ℝ) :
    S.lens C w p a b G H = ⊥
  vanish {G : Profile K.G} (hg : G.toFun ≤ᵐ[K.κ] F) {r : ℝ} (hr : 0 < r)
      (high : ∀ᵐ z ∂K.κ, G z ≠ 0 → r < Real.exp z.1.toAdd)
      {v a b : ℝ} (hv : 0 ≤ v) (le : v ≤ w) (hab : a ≤ b) (len : b-a ≤ (w-v-D)*r) (C) :
    S.radWin C p v w p a b (S.aper C w p a b G) = ⊥

lemma Valid.vivid [LengthComplete R.G] (s : S.Valid) (hp : p ∈ S.m.retained)
    (ha : Arc K p F) :
    ∃ D, ∀ᶠ w in atTop, S.Vivid p F D w := by
  have v := s.atPrime hp
  have u := s.station hp
  obtain ⟨x,y,c,len,hc,hF⟩ := ha.slab
  refine ⟨c * logPrime p, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (c * logPrime p)] with w hw wide
  have rank {G : Profile K.G} (hg : G.toFun ≤ᵐ[K.κ] F) (a b : ℝ) :
      rk (⊤ : Sb (S.P.reduce p a b (S.t.T w).obj)) - rk (S.l.actual p w a b G) =
      Arith.width a b * S.t.mult * G.mass := by
    have eq : G.toFun =ᵐ[K.κ] (G ⊓ slab x y c).toFun :=
      (hg.trans hF).mono fun _ le => (min_eq_left le).symm
    have me : G.mass = (G ⊓ slab x y c).mass := integral_congr_ae eq
    rw [(v.actual_laws hw a b).of_ae_eq eq, me]
    exact v.actual_rank_slab len.le hc wide inf_le_right a b
  have exactness {G : Profile K.G} (hg : G.toFun ≤ᵐ[K.κ] F) (a b : ℝ) :=
    v.sp_actual_of_rank hw (rank hg a b)
  refine ⟨exactness .rfl, ?_, ?_⟩
  · intro G H hg hh hd C a b
    have hs : (G ⊔ H).toFun ≤ᵐ[K.κ] F :=
      (hg.and hh).mono fun _ h => max_le h.1 h.2
    have hi : (G ⊓ H).toFun =ᵐ[K.κ] (0 : Profile K.G) := by
      filter_upwards [hd] with z hz
      change min (G z) (H z) = 0
      rcases hz with h|h
      · rw [h, min_eq_left (H.nonneg_apply _)]
      rw [h, min_eq_right (G.nonneg_apply _)]
    have l := v.actual_laws hw a b
    apply ofDual.injective
    rw [u.scalar_lens, exactness hg, exactness hh, ← l.inf_of_rank (rank hs a b),
      l.of_ae_eq hi, l.zero, Arith.Place.lft_top, ofDual_bot]
  · intro G hg r hr high t a b ht le hab len C
    apply u.scalar_rad
    rw [exactness hg]
    have fit : G.toFun ≤ᵐ[K.κ] slab (Real.log r) y c := by
      filter_upwards [high, hg.trans hF] with z hz h
      rcases (G.nonneg z).eq_or_lt with he|pos
      · exact he.symm.trans_le (Profile.nonneg ..)
      obtain ⟨m,k⟩ := (le_slab hc).mp le_rfl z (pos.trans_le h)
      rw [bar_mem _ _ (show z ∈ TimeGroup.rect (Real.log r) y Set.univ from
        ⟨⟨(Real.log_lt_iff_lt_exp hr).mpr (hz pos.ne'),m.2⟩, Set.mem_univ _⟩)]
      exact (h.trans k).trans (le_max_left ..)
    refine le_trans ?_ ((v.actual_laws hw a b).of_ae_le fit)
    exact v.rad_le_actual_slab hc le_rfl ht le hab (by rwa [Real.exp_log hr])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
