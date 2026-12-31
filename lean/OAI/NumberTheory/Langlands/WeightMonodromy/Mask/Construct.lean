module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MaskDefs
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.FRep.GeoInductionBasic
import OAI.NumberTheory.Langlands.FRep.Regular
import OAI.NumberTheory.Langlands.FRep.GlobalRes
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.FactorsBase
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-!
# The regular mask and constituent transfer
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mask

open FRep Classical

variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)}

private theorem ss (hc : X.IsContinuous) (hr : X.FinitelyRamified) :
    ∃ Z : FRep (QpBar p) (AbsGal ℚ), Z.TraceOK ∧ Z.char = X.char ∧
      ∀ {F : Type} [Field F] (g : ClosureHom ℚ F),
        (Z.galRes g).factors = (X.galRes g).factors := by
  induction X using ses_induction with
  | zero X hd =>
    have : X.TraceOK := ((iso_zero_iff _).mpr hd).traceOK_iff.mpr traceOK_zero
    exact ⟨X,this,rfl,fun _ => rfl⟩
  | step A X B e h ih =>
    have i := e.isSubquotient_left
    have j := e.isSubquotient_right
    have ha : A.TraceOK := ⟨hc.of_subquotient i,hr.of_subquotient i,h.semisimple⟩
    obtain ⟨Z,hz,t,fac⟩ := ih (hc.of_subquotient j) (hr.of_subquotient j)
    exact ⟨_,ha.prod hz,by rw [char_prod,t,e.char],fun g => by
      rw [galRes_prod,factors_prod,fac,(e.galRes g).factors]⟩

public theorem construct [IndFrobAPI] (hc : X.IsContinuous) (hr : X.FinitelyRamified)
    {K : Type} [Field K] [NumberField K] (f : ClosureHom ℚ K) (hn : f.range.Normal) :
    ∃ Y : FRep (QpBar p) (AbsGal ℚ), Y.TraceOK ∧
    (∀ v : FinPlace ℚ, Y.aFrobTrace v =
      if v.aFrob ∈ f.range then f.range.index * X.aFrobTrace v else 0) ∧
    ∀ {F : Type} [Field F] (g : ClosureHom ℚ F)
      {W : FRep (QpBar p) (AbsGal F)}, W.Simple → W.IsSubquotient (X.galRes g) →
          W.IsSubquotient (Y.galRes g) := by
  let Z := (X.galRes f).galInd f
  have e : X.Embeds Z := X.embeds_comp_ind _
  have z : Z.IsContinuous :=
    (isContinuous_galInd_iff _ _ f.finite).mpr (hc.galRes f)
  obtain ⟨Y,y,t,fac⟩ := ss z ((hr.galRes f).galInd f)
  refine ⟨Y,y,fun v => ?_,fun g W h i => ?_⟩
  · change Y.char _ = _
    rw [t]
    exact X.char_comp_ind _ (f.injective_galMap f.finite) _
  · rw [← irr_mem_factors _ h, fac, irr_mem_factors]
    exact i.trans (e.isSubquotient.galRes g)

end OAI.NumberTheory.Langlands.WeightMonodromy.Mask
