module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Basic specialization of rational cuts at a point. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {A B : R.Bundle} {X : R.C} {U V : A.Cut}

namespace PointFunctor

variable (P : PointFunctor R)

theorem sub_le_iff (S T : Sb X) :
    P.F.toAF.sub S ≤ P.F.toAF.sub T ↔ P.point.arrow (S.incl ≫ₐ T.proj) = 0 := by
  rw [← P.map_eq_zero_iff, AF.map_seq, ← Mor.range_le_ker_iff,
    ← (AF.rightExact_iff.mp P.rightExact T.short).1.range]
  rfl

theorem sp_eq_iff (Q : PointFunctor R) (e : P.point = Q.point) :
    P.sp A U = P.sp A V ↔ Q.sp A U = Q.sp A V := by
  simp only [le_antisymm_iff, sp, sub_le_iff, e]

theorem sat_monic (h : A.Rational U) : (P.F.map (A.sat U).incl).Monic := by
  have := h.isSat.2
  exact (P.short (A.sat U).short).monic

theorem size_sp (h : A.Rational U) : (len _).sb (P.sp A U) = R.rank U.obj := by
  refine ((len _).rk_monic (P.sat_monic h)).trans ?_
  rw [P.rank_bundle, ← A.rank_fiber,
    h.fiber_sat]

theorem sp_range {f : Mor X A.obj} (hf : f.Monic) (h : (P.F.map f).Monic) :
    P.sp A (A.fiber f.range) = (P.F.map f).range := by
  have q := A.rational_fiber f.range
  symm
  apply (len_faithful _).sb_eq
  · rw [← P.rightExact.sub_range]
    exact P.F.toAF.sub_mono (q.le_sat_iff.mpr le_rfl)
  rw [P.size_sp q, A.rank_fiber, ← P.rank_bundle]
  exact ((len _).rk_monic h).trans ((len _).iso (P.F.iso
    (hf.iso f.range.incl_monic f.range.range_incl.symm)))

theorem sp_iso (e : IsoA A.obj B.obj) (h : A.Rational U) :
    P.sp B ((A.map B e.hom).push U) = (P.F.map e.hom).push (P.sp A U) := by
  let f := (A.sat U).incl ≫ₐ e.hom
  have hm : (P.F.map f).Monic := by
    rw [AF.map_seq]
    exact (P.sat_monic h).seq (P.F.iso e).hom_monic
  have r : f.range = e.hom.push (A.sat U) := by simp [f, Mor.range_seq]
  have hf := P.sp_range ((A.sat U).incl_monic.seq e.hom_monic) hm
  rw [← P.rightExact.sub_range, r, A.fiber_push, h.fiber_sat,
    P.rightExact.sub_push] at hf
  exact hf

end PointFunctor

theorem Point.ClearCut.rational {x : Point R} (h : x.ClearCut A U V) : A.Rational V := by
  have : A.d V = 0 := h.1
  exact Bundle.d_ne_bot.mp (by simp [this])

theorem Point.ClearAt.iso {x : Point R} (h : x.ClearAt A) (e : IsoA A.obj B.obj) :
    x.ClearAt B := by
  intro U hU
  obtain ⟨V, k⟩ := h _ (hU.push A e.inv)
  refine ⟨(A.map B e.hom).push V, (A.d_map_iso B e V).trans k.1, ?_⟩
  have hu := x.rep.sp_iso e.symm hU
  change x.rep.sp A ((B.map A e.inv).push U) = (x.rep.F.map e.inv).push _ at hu
  rw [x.rep.sp_iso e k.rational, ← k.2, hu, ← Mor.seq_push, ← AF.map_seq]
  simp

end OAI.NumberTheory.Langlands.FundamentalCurve
