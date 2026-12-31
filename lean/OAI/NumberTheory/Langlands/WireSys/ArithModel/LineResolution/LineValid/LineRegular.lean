module

public import OAI.NumberTheory.Langlands.LineNear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DenseBundles
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongAt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle

/-! Regularity tests for line resolutions -/

public section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.LineResolution.LineValid

open ArithmeticIntersections Arith

variable {ι : Type} {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {M : S.ArithModel} {l : ι → M.R.UnitForm} {H : M.LineResolution ι} (v : H.LineValid l)

include v

theorem realizes : H.Realizes :=
  ⟨v.full, v.generates.generic, v.realize_cut, v.cutExact⟩

theorem coherent (h : M.Regular) : H.R.Coherent := by
  let := h.complete
  let := h.coherent
  exact v.realizes.coherent

theorem isDense (h : M.Regular) (hl : ∀ i, edist (H.line i) 0 < ⊤) :
    H.R.IsDense where
  dense A := by
    obtain ⟨X,e,he⟩ := v.generates.forms A.form
    let L := e.eval H.F.toAF H.line
    obtain ⟨B,i,p,hi,hp⟩ := (L.rep.interval_iff A).mp (by rw [L.form_rep]; exact he)
    refine Bundle.dense_of_epic (B := B)
      (Bundle.dense_of_monic (B := L.rep) ?_ hi.monic) hp
    exact (v.realizes.dense h X).mono fun _ hx =>
      (Form.rational_iff_of_edist_lt (e.edist_lt _ hl) _).mpr
        (((H.bundle X).rational_form _).mpr hx)

theorem strong_iff (h : M.Regular) :
    H.realize.Strong ↔
      ∀ ⦃X : C⦄ (e : LineExpr ι X), H.realize.KeepsAt (e.eval H.F.toAF H.line).rep := by
  let := h.coherent
  let := v.coherent h
  rw [Map.strong_iff_strongAt]
  refine ⟨fun hh _ _ => (hh _).keepsAt v.cutExact, fun hk A => ?_⟩
  obtain ⟨X,e,he⟩ := v.generates.forms A.form
  let L := e.eval H.F.toAF H.line
  obtain ⟨B,i,p,hi,hp⟩ := (L.rep.interval_iff A).mp (by rw [L.form_rep]; exact he)
  have : H.realize.KeepsAt B := (hk e).satMono hi
  exact (this.epic hp).strongAt v.cutExact

end OAI.NumberTheory.Langlands.WireSys.ArithModel.LineResolution.LineValid
