module

public import OAI.NumberTheory.Langlands.CommonDefs
public import OAI.NumberTheory.Langlands.WD.Fss
import OAI.NumberTheory.Langlands.WDCommon
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.WD.FssOps
import OAI.NumberTheory.Langlands.WD.MapFss
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Frobenius-semisimplified fields and the case of zero monodromy
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mixed

open FRep

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {ι : AlgClosure ℚ →+* k}
  {E D : IntermediateField ℚ (AlgClosure ℚ)}

variable {X Y : WD k W}

lemma defined_fss (h : DefinedWD ι E X) : DefinedWD ι E X.fss := by
  obtain ⟨M, h⟩ := h
  refine ⟨M.fss, ?_⟩
  rw [WD.fss, WD.map_untwist, ← WD.unipotent_eq _ (M.unipotent_spec.map _)]
  exact h.fss

lemma fss_r (hc : X.r.char = Y.r.char) : X.fss.r.Iso Y.fss.r :=
  (X.fss_fss.semisimple.iso_iff_char_eq Y.fss_fss.semisimple).mpr (by
    rw [X.char_fss, Y.char_fss, hc])

lemma defined_clear (h : DefinedWD ι E X)
    (hx : X.N = 0) (hy : Y.N = 0) (hc : X.r.char = Y.r.char) :
    DefinedWD ι E Y.fss := by
  obtain ⟨e⟩ := fss_r hc
  refine (defined_fss h).congr ⟨⟨e, fun x => ?_⟩⟩
  rw [show X.fss.N = 0 from hx, show Y.fss.N = 0 from hy,
    LinearMap.zero_apply, LinearMap.zero_apply]
  exact e.toLinearEquiv.map_zero
