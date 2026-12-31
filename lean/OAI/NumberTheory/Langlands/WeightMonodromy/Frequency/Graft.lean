module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Leaves
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.GeomAPI
public import OAI.NumberTheory.Langlands.FrobAPI
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.TraceInduction
import OAI.NumberTheory.Langlands.FRep.Semisimple
import OAI.NumberTheory.Langlands.GoodPrimeTrace
import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Number field case by induction
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open FRep _root_.Filter PNT

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}
  (ι : QpBar p ≃+* ℂ) {w : ℤ} {S : Finset (FinPlace F)}

private noncomputable def viaQ : ClosureHom ℚ F := ClosureHom.of (algebraMap ℚ F)

private lemma multiplicity : (X.galInd viaQ).tateMult w = X.tateMult w := by
  unfold tateMult
  split
  · rw [← galRes_tateLine p _ (viaQ (F := F))]
    exact homDim_ind X (tateLine ℚ p (w/2)) viaQ.galMap.toMonoidHom
  · rfl

variable [IndFrobAPI]

private lemma coefficient (hx : X.FinitelyRamified) (T : Finset (FinPlace ℚ)) :
    partialTrace (X.galInd viaQ) ι w T =ᶠ[cofinite] gathered (partialTrace X ι w S) := by
  filter_upwards [eventually_aFrobTrace_galInd hx viaQ, T.eventually_cofinite_notMem,
    FinPlace.eventually_over (algebraMap ℚ F) S.eventually_cofinite_notMem] with v he hv hs
  rw [partialTrace, ite_eq_right hv, he, FinPlace.overOne, map_sum, Finset.smul_sum,
    Finset.sum_filter]
  change ∑ u ∈ v.over (algebraMap ℚ F),
    (if u.inertiaDegOf (algebraMap ℚ F) = 1 then _ else _) = _
  apply Finset.sum_congr rfl
  intro u hu
  have hr := (FinPlace.mem_over ..).mp hu
  have hq : u.p.val = v.q := by rw [v.q_rat, ← hr, u.p_restrict]
  have hi : u.inertiaDegOf (algebraMap ℚ F) = 1 ↔ u.q = v.q := by
    rw [← FinPlace.q_pow_inertiaDegOf hr]
    exact (pow_right_strictMono₀ v.one_lt_q).injective.eq_iff.symm.trans (by simp)
  rw [first, partialTrace, ite_eq_right (hs u hu), hq]
  simp only [hi]
  split
  · rename_i h
    rw [h]
  · rfl

variable [PeriodRings] [LocalWDData] [GeoAPI] [IndGeomAPI] [GoodPrimeTheorem] [AwayTheorem]

private lemma transfer_setup (h : ForPartial X w S) :
    ∃ T, ForPartial (X.galInd viaQ) w T := by
  have hg := h.geom.galInd viaQ
  have hf := eventually_cofinite.mp hg.eventually_good
  refine ⟨hf.toFinset,hg,h.semisimple.ind _,?_,by simp⟩
  have hx : X.GoodWeight w :=
    S.eventually_cofinite_notMem.mono fun v => radius h
  intro Y hs e
  have hw := (hx.galInd h.geom.finitelyRamified viaQ).of_isSubquotient e
  have gp := GoodPrimeTheorem.simple (hg.of_subquotient e) hs
  obtain ⟨n,hn⟩ := gp.weight_int
  rw [hw.unique (gp.goodWeight hn) hs.dim_pos]
  exact hn

/-- Number field estimates and half-plane continuation from the ℚ estimate. -/
public theorem numberFieldConclusion_of_Q (hq : DyadicOverQ) :
    NumberFieldConclusion := by
  intro F _ _ p _ X ι w S h
  suffices Law (ideals F) (partialTrace X ι w S) (X.tateMult w) from
    ⟨this.dyadic,this,half_plane h this⟩
  refine law_of_gathered ?_ (by positivity) (trace_bound ι h)
  obtain ⟨T,ht⟩ := transfer_setup h
  rw [← multiplicity]
  exact (hq _ ι w T ht).2.congr (coefficient ι h.geom.finitelyRamified T)

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
