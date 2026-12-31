module

import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.LocalContact
import OAI.NumberTheory.Langlands.Profile.ThinMass
import OAI.NumberTheory.Langlands.Profile.ThinCover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal.ThinDistance
import OAI.NumberTheory.Langlands.SplitMean
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory ArithmeticIntersections Arith Profile TimeGroup Filter _root_.Topology
open scoped ENNReal

lemma Profile.HasSafeEndpoints.ae {F : GField} {b : Profile F.G} (h : b.HasSafeEndpoints) :
    ∀ᵐ z ∂artinLambda F, ContinuousAt b z := by
  obtain ⟨E,hc,dis,a⟩ := h.dates
  have u : ∀ᵐ z ∂(artinLambda F).restrict (archSet _), z.1.toAdd ∉ E := by
    rw [restrict_artinLambda_archSet]
    exact (ae_measureAvg _).mpr (fun _ => archLambda_ae_time _ (P := fun t => t ∉ E)
      (by simpa [ae_iff] using hc.measure_zero volume))
  exact ((ae_restrict_iff' (measurable_archSet _)).mp u).mono
    (fun z k => a _ fun e => k (fun p => Set.disjoint_left.mp dis e p) e)

namespace Base

variable {B : Base} {F : GField} (h : (B.artin F).ContactLaw)
include h
section
variable {L} {t : Tape B.P L} {l : t.Label F.G} (p : l.Speaks (B.artin F))
    {w : ℝ} {H A C : Profile F.G}
include p

omit h in
private lemma mult : 0 < t.mult :=
  let ⟨_,phase,_⟩ := p.phase
  phase.tape.mult_pos

lemma average_degree (ok : l.BraidOK w H A C) :
    B.R.deg (l.slots.braid w H A C).range.quot =
      t.mult * ∫ z, A.interaction C z ∂(B.artin F).intensity := by
  rw [(h.braid p).size (IsBoundedSize.degree _) ok]
  congr 1
  exact h.ideal.mass ⟨A.interaction_nonneg C, (h.braid p).interaction ok⟩

lemma average_swap (ok : l.BraidOK w H A C) :
    ENNReal.ofReal (B.R.deg (l.slots.braid w H A C).range.quot) =
      ENNReal.ofReal t.mult *
        ∫⁻ a, ENNReal.ofReal (A a * scale a) *
          (∫⁻ z, ENNReal.ofReal (C (a*z)) ∂(B.artin F).intensity) ∂kappa F.G := by
  have := h.finite.sigmaFinite
  rw [average_degree h p ok, ENNReal.ofReal_mul (mult p).le,
    ofReal_integral_eq_lintegral_ofReal ((h.braid p).interaction ok)
      (.of_forall (A.interaction_nonneg C)), interaction_swap]

end

lemma thin_estimate [B.Valid] [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.GreenTheory]
    (eq : (B.artin F).intensity = artinLambda F) : B.ThinEstimate F := by
  have := h.finite.sigmaFinite
  intro x C b hb dates ε e
  have ae : ∀ᵐ z ∂(B.artin F).intensity, ContinuousAt b z := eq ▸ dates.ae
  have k : 0 < ε/3 := by positivity
  obtain ⟨bi,E,ec,off,be,near,V,v,vc⟩ :=
    thin_cover h.finite x C b hb dates.off ae (lt_add_of_pos_right _ k)
  obtain ⟨U,u,low⟩ := interaction_lower x C b hb ae bi (sub_lt_self _ k)
  have bc : InCone (B.artin F).intensity b := ⟨b.nonneg,bi⟩
  have test : E.ContactTest := ⟨ec,off⟩
  refine ⟨_,inter_mem v (continuous_fst.continuousAt.preimage_mem_nhds u),?_⟩
  intro L t l p w H A ok a s
  dsimp only
  have sup : Function.support A ⊆ U := fun _ ha =>
    (s (shadow_mem ((A.nonneg _).lt_of_ne ha.symm))).2
  have g := B.greenLaw F p
  have r := g.slots.valid.rank_grade (g.braid ok).left
  rw [l.slots_mult, mass_add, add_sub_cancel_left] at r
  have pos := mult p
  refine ⟨r.symm ▸ mul_pos pos a, Ideal.distance_estimate _ _
    (h.ideal.antitone bc (h.cone test) be) ((h.ideal.tracks l p).cap ok test
      (vc A (s.trans Set.inter_subset_left))) ((g.braid ok).torsion) ?_⟩
  rw [r, average_degree h p ok, h.ideal.mass bc, h.ideal.mass (h.cone test)]
  have hi := mul_le_mul_of_nonneg_left near.le (mul_pos pos a).le
  have lo := mul_le_mul_of_nonneg_left (low A sup ((h.braid p).interaction ok)) pos.le
  linarith only [hi, lo]

end Base
end OAI.NumberTheory.Langlands
