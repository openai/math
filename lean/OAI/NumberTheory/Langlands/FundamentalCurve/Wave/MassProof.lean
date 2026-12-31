module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
import OAI.NumberTheory.Langlands.FreqInd
import OAI.NumberTheory.Langlands.FRep.FrobeniusMore
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.ModeMass
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple

/-!
# Multiplicity formula by absolute decomposition and Frobenius reciprocity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Analysis.Langlands

open TimeGroup _root_.MeasureTheory Complex FlowRep

variable {K : Type*} [Group K] [TopologicalSpace K]

section Even

variable (X : URep.Class (TimeGroup K)) (t : ℝ)

theorem even_mass :
    Mass (X.rep.ρ.IntertwiningMap
      ((HilbRep.trivial (TimeGroup K)).timeTwist (I * t)).rep)
      (X.timeMult t) := by
  let χ : TimeGroup K →ₜ* ℂ := (timeChar t).comp (.fst _ _)
  let Y := FRep.line χ.toMonoidHom
  change Mass (X.rep.Hom Y) (Y.homDim X.rep)
  have hu : Y.UNITARY := FRep.unitary_line _ χ.continuous (fun _ ↦ norm_timeChar _ _)
  rw [hu.semisimple.homDim_comm X.urep.rep_UNITARY.semisimple]
  exact ⟨inferInstance, rfl⟩

end Even

variable [MeasurableSpace K] [Wave K]

theorem absolute_mass
    (V : HilbRep (TimeGroup K)) [Realizes V] (X : URep.Class (TimeGroup K)) (t : ℝ) :
    Mass (X.rep.ρ.IntertwiningMap (V.timeTwist (I * t)).rep) (freqTime X {t}) := by
  induction X using URep.Class.mode_induction with
  | zero =>
    have h : (0 : URep.Class (TimeGroup K)).rep.Iso 0 :=
      FRep.cl_eq_iff.mp ((URep.Class.rep_cl _).trans URep.Class.toClass_zero)
    rw [freqTime_zero, Measure.coe_zero, Pi.zero_apply]
    exact zero_mass.of_equiv (pre h.some)
  | mode p =>
    have he : (· - p.2) ⁻¹' {t} = {p.2 + t} := by
      ext
      simp only [Set.mem_preimage, Set.mem_singleton_iff, sub_eq_iff_eq_add, add_comm]
    rw [freqTime_irred, Measure.map_apply (by fun_prop) (measurableSet_singleton _), he]
    exact (modeMass_twist V p t).of_equiv (pre p.irred_iso.some)
  | add X Y hx hy =>
    rw [freqTime_add, Measure.add_apply]
    exact (hx.prod hy).of_equiv (pre (X.rep_add Y).some ≪≫ₗ prodEquiv)

variable [IsTopologicalGroup K] [CompactSpace K]

theorem massLaws (H : Harmonic K) [Realizes H.toHilbRep] :
    MassLaws H where
  formula d B X t := by
    fin_cases d
    · exact even_mass X t
    · have := (goodInd_incl B).finiteIndex
      change Mass _ (freqSub B X {t})
      rw [← freqTime_ind]
      exact (absolute_mass H.toHilbRep _ t).of_equiv
        ((X.rep.indHomEquiv (H.toHilbRep.timeTwist (I * t)).rep
          (f := (incl B).toMonoidHom) (isOpenEmbedding_incl B).injective).symm ≪≫ₗ
          pre (X.rep_ind (goodInd_incl B)).some.symm)
    · exact even_mass X t

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
