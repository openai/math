module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorDetection
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison
public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec
public import OAI.NumberTheory.Transcendence.Geo.Limit.BasicFacts
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorChannel
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.CrCell

/-!
# Detection for geometric systems

Here we identify frame-coordinate crystalline Frobenius from
`cr_rationalPhi` with an operator satisfying our `Channel`
criterion.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector

open Deep Groups Geo LogFam Matrix Cell AlgebraicGeometry Arith.Local Filter

private lemma cr_channel [ArtinKit] [DRComparison]
    (pp : PP) [pp.Basic] (h : pp.Crystalline)
    (X : SchFT ℚ) (i : ℤ)
    {I : Type} [DecidableEq I] [Fintype I]
    (r : (Cell.single X).Frames (algebraMap ℚ ℂ) i I)
    (p : Nat.Primes) (ι : qbar →+* Qpbar p) :
    Channel X i r.d ((pEmbedAlg p ι).comp (algebraMap ℚ_[p] _))
      ((r.sys pp ⊥).cr pPhi p ι).val.mulVecLin := by
  obtain ⟨o, ho⟩ := h
  intro Z hZ Y _ a ha b hb c hc
  obtain ⟨ψ⟩ := ho.rational hZ hb i
  rw [(r.cr_rationalPhi p ι ha (Subsingleton.elim ..) ψ c hc).2]
  refine ⟨o, ψ.absPhi, fun x => ?_⟩
  funext j
  change ((pEmbedAlg p ι).comp (algebraMap ℚ_[p] _)) (c.repr (PP.toGeneric b i (ψ.absPhi.φN x)) j) = _
  rw [← ψ.compat, ← LinearMap.toMatrix_mulVec_repr c]
  exact RingHom.map_mulVec _ _ _ j

public theorem Detection.assemblyStep [Spread.BasicFacts.{0}] [CohFacts]
    [DRComparison] [ArtinKit] : Detection := by
  intro pp hbasic hc n B X hs hp x hx I inst fin r
  filter_upwards [B.detects_eventually X ⟨hs, hp⟩ x hx r.d] with p h
  intro i
  exact ⟨_, h _ _ (cr_channel pp hc X _ r p i)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector
