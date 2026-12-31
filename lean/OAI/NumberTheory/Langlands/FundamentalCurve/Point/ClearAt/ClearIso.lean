module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PointDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.AFBasic

/-! # Clarity under bundle isomorphism -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open ArithmeticIntersections Arith

public theorem ClearAt.of_bundle_iso {R : Arith} {x : Point R} {A B : R.Bundle}
    (h : x.ClearAt A) (i : IsoA A.obj B.obj) : x.ClearAt B := by
  intro U hu
  obtain ⟨V,hv,k⟩ := h _ (hu.push A i.inv)
  have rat : A.Rational V :=
    Bundle.d_ne_bot.mp (by rw [show _ = _ from hv]; simp)
  have sat := A.satMono_of_isIso B i.hom_isIso
  refine ⟨(A.map B i.hom).push V, (A.d_push B sat V).trans hv, ?_⟩
  have e : (A.map B i.hom).push ((B.map A i.inv).push U) = U := by
    rw [← Mor.seq_push,Bundle.map_seq_map,i.inv_hom,Bundle.map_aid,Mor.aid_push]
  rw [← e, PointFunctor.sp,PointFunctor.sp,
    A.sat_push B sat rat,A.sat_push B sat (hu.push ..),
    x.rep.rightExact.sub_push,x.rep.rightExact.sub_push]
  exact congrArg _ k

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
