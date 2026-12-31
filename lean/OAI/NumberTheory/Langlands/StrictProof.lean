module

public import OAI.NumberTheory.Langlands.ComparisonLabelBasic
public import OAI.NumberTheory.Langlands.ComparisonStrict
public import OAI.NumberTheory.Langlands.ComparisonAPI
import OAI.NumberTheory.Langlands.FRep.ArithmeticMatch
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.TraceRestriction
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.WD.MapFss
import OAI.NumberTheory.Langlands.WD.MapBasic
import OAI.NumberTheory.Langlands.WDCommon
import OAI.NumberTheory.Langlands.FRep.ScalarSubquot

/-!
# Deriving strict compatibility from away comparison
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD

variable {k l W : Type} [Field k] [CharZero k] [Field l] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {X : WD k W} {Y : WD l W} {ι : k →+* l}

lemma inducesStrict (h : (X.map ι).Iso Y) : X.InducesStrict ι Y := by
  obtain ⟨e⟩ := h
  let f := e.toLinearEquiv.toLinearMap.comp (X.toMap ι)
  have hf : IsBC f := (IsBC.equiv _).comp (X.isBC_toMap ι)
  have hc (g : W) (x : X) : f (X.r.ρ g x) = Y.r.ρ g (f x) := by
    change e (X.toMap ι _) = _
    rw [← ρ_toMap]; exact e.intertwine _ _
  have hn (x : X) : Y.N (f x) = f (X.N x) := by
    symm
    change e (X.toMap ι _) = _
    rw [← N_toMap]; exact e.map_N _
  have hp (a : ℕ) (x : X) : (Y.N ^ a) (f x) = f ((X.N ^ a) x) := by
    induction a with
    | zero => rfl
    | succ a ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hn]
  refine ⟨e.iso, ?_, fun a b => FRep.map_subquot_of_isBC f hf hc
      (hf.spanMap_range (hp a)) (hf.spanMap_range (hp b)),
    fun a b => FRep.map_subquot_of_isBC f hf hc (hf.spanMap_ker_field hf (hp b))
      (hf.spanMap_ker_field hf (hp a))⟩
  rw [fss, map_untwist, ← unipotent_eq _ (X.unipotent_spec.map ι)]
  exact e.iso.fss

end OAI.NumberTheory.Langlands.WD

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep

variable [LocalWDData] [TraceTheorem] [ArithmeticDual] [AwayComparison]

theorem strict_of_away (full : FullImpl) : StrictCompatibility := by
  intro F _ _ a t E β h
  have ha : (a.X.tate t).ArithmeticBound a.ι E β :=
    h.elim id fun hs =>
      (RecognitionTheorem.sparse (a.ok.tate t) hs).arithmeticBound (a.ok.tate t).2
  have hx : a.X.Arithmetic a.ι := ⟨_, _, _, ha⟩
  have hf : a.X.TraceField a.ι E := (traceField_tate_iff t).mp ha.traceField
  obtain ⟨D, leD, fd, hd⟩ := ha.uniform a.ok
  have ht (b : TraceMember F) (hb : Tested a b) : a.X.SameTrace a.ι b.X b.ι :=
    hb.elim id (hx.sameTrace_of_sparse a.ok b.ok)
  refine ⟨.inl hx.sameTrace, D, leD, fd, ?_⟩
  intro K _ _ f b hb
  have tb := ht b hb
  have ab := hx.transfer tb
  have match' (c : TraceMember F) (hc : Tested a c) : b.Match c f :=
    TraceMember.Agrees.toMatch (tb.symm.trans (ht c hc)) full ab f
  refine ⟨match', fun v hv => ⟨?_, ?_⟩⟩
  · have ob := b.ok.galRes f
    have ar := ab.galRes b.ok.2 f
    obtain ⟨M, hm, hr⟩ := AwayComparison.rational ob ar
      ((hf.transfer tb).galRes f b.ok.2) v hv
    refine ⟨M, fun σ => WD.inducesStrict (hr σ), ?_⟩
    intro c hc hvc
    exact WD.inducesStrict ((AwayComparison.compare ob (c.ok.galRes f) ar
      (match' c hc).member.2.2 v hv hvc).transport hm)
  · intro V hV
    have ov := hV.ok ab
    have av := hV.arithmetic ab
    have fv : V.TraceField b.ι D := hd b.ok tb f (by rw [galRes_withTate]; exact hV)
    obtain ⟨M, hm, hr⟩ := AwayComparison.rational ov av fv v hv
    refine ⟨M, fun σ => WD.inducesStrict (hr σ), WD.inducesStrict hm, ?_⟩
    intro c hc hvc W hW tv
    exact WD.inducesStrict ((AwayComparison.compare ov (hW.ok (hx.transfer (ht c hc)))
      av tv v hv hvc).transport hm)

end OAI.NumberTheory.Langlands.WeightMonodromy
