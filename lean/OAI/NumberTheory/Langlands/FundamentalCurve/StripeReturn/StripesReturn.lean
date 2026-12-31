module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Stripes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC.CountableEC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PayCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BackCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Returning stripes in an EC arithmetic

Diagonal limits realize clear cuts with the same tests (`Cheap.exists_clear`).
Return jointly once along the EC return filter.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.StripeReturn

open ArithmeticIntersections Arith Filter
open scoped Ac

public theorem of_loop [LimitsAPI] [DiagonalAPI] {R : Arith} {Λ}
    (h : EC R Λ) : StripeReturn R where
  ret {A B} hA hB {X Y} _ _ {d p q} hp hq hle heq := by
    let := h.full
    obtain ⟨T,L,s,l,m,diag,b,hT,_,_,_,_⟩ := h.exists_loop UFrame.omega
    have ht : Tendsto (fun n : ℕ => (n : ℝ)) UFrame.omega.f atTop :=
      tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop
    obtain ⟨P,hP,hcP⟩ := hp.exists_clear ht (diag.bridge A)
      ((diag.strong.neutral_bundle_iff A).mpr hA)
    obtain ⟨Q,hQ,hcQ⟩ := hq.exists_clear ht (diag.bridge B)
      ((diag.strong.neutral_bundle_iff B).mpr hB)
    let Z := (m.tg.mul A.gen B.gen).hom.push (P.boxPlus Q)
    have hz : (diag.bridge (A.tensor B)).Cut (fun i => (p i).boxPlus (q i)) Z := by
      unfold Z
      rw [diag.tensor, ← m.mul_hom]
      exact (hP.boxPlus hQ).via _
    have hx : gap (m.g.sub X) Z = 0 := by
      apply tendsto_nhds_unique ((diag.cut _ X).tendsto_gap hz)
      exact tendsto_const_nhds.congr (fun i => (gap_eq_zero.mpr (hle _)).symm)
    have hy : gap (m.g.sub Y) Z = d := by
      apply tendsto_nhds_unique ((diag.cut _ Y).tendsto_gap hz)
      exact tendsto_const_nhds.congr (fun i => (heq _).symm)
    apply (eventually_const (f := b.l)).mp
    filter_upwards [b.backCut_clear A, b.backCut_clear B, b.backCut_boxPlus A B,
      b.backCut_sub _ X, b.backCut_sub _ Y, b.backCutHom (A.tensor B)]
      with r ca cb bx ox oy hhom
    obtain ⟨f,hf,hh⟩ := hhom
    refine ⟨_,_,(ca _).mpr hcP,(cb _).mpr hcQ,?_,?_⟩
    · rw [← gap_eq_zero, ← ox, ← bx, ← hh, f.gap_apply, hf, one_mul]
      exact hx
    · rw [← oy, ← bx, ← hh, f.gap_apply, hf, one_mul]
      exact hy

end OAI.NumberTheory.Langlands.FundamentalCurve.StripeReturn
