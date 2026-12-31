module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchParcel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchBill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Isogeny
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Parcels and kernel isogenies
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {U V : R.Bundle} {D : R.C}

theorem FromOn.kernel (h : FromOn V D) [IsTorsion D] :
    ∃ u : R.Isogeny, u.tgt = V ∧ Nonempty (IsoA u.loss D) := by
  obtain ⟨q,hq⟩ := h
  let e := q.ker.proj_epic.iso hq q.ker.ker_proj
  have hx : V.fiber q.ker = (aid V.gen).range := by
    rw [Mor.range_aid,V.fiber_eq_top,← R.rk_eq_zero,R.rk_iso e,R.rk_eq_zero]
    infer_instance
  let K := V.sub q.ker (aid _) (Mor.IsIso.aid _).monic hx
  have hiso : (K.map V q.ker.incl).IsIso := by
    rw [V.sub_map ..]
    exact Mor.IsIso.aid _
  refine ⟨⟨K,V,q.ker.incl,hiso⟩,rfl,?_⟩
  change Nonempty (IsoA q.ker.incl.range.quot D)
  rw [Sb.range_incl]
  exact ⟨e⟩

theorem fee_isogeny (u : R.Isogeny) : fee u.src u.tgt u.hom = u.loss :=
  congrArg Sb.quot (u.src.im_map u.tgt _)


theorem fee_torsion {f} (r : U.Rat V f) (h : f.IsIso) :
    IsTorsion (fee U V f) :=
  (V.fiber_eq_top _).mp (r.fiber_im.trans h.epic.range)

theorem fee_fromOn (U V : R.Bundle) (f) : FromOn V (fee U V f) :=
  ⟨_, Sb.proj_epic _⟩

theorem Valid.iso_eq {a : R.C → ℝ} (h : Valid a) {D E : R.C} (e : IsoA D E) :
    a D = a E := by
  obtain ⟨w,rfl⟩ := h.realizable
  exact (len _).iso (w.F.iso e)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

