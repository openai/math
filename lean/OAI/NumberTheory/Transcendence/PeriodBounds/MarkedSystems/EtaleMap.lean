module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Étale pass maps on markings

Local homeomorphism and analytic germ lifts. In the finite étale case
every mark can be lifted.

Reuses/adapts throughout, e.g., Museum PlanarExtension, Geo.An for the
analytic point maps, Glass for marked lifts.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open AlgebraicGeometry _root_.Topology Analytic Filter

variable {H J : Hall}

namespace Hall

private def offingEval (s : H.Mark) := Sp.pt (H.eval s)

private def offingEmbed (x : H.Pt) := Sp.pt x.toRingHom

private lemma offingClopen (H : Hall) :
    IsOpenEmbedding (offingEmbed (H := H)) ∧ IsClosedEmbedding (offingEmbed (H := H)) := by
  let e := Sol.ptHomeo (algebraMap H.E ℂ) H.A
  let q := Sp.map (algebraMap H.E H.A)
  let t := Sp.pt (algebraMap H.E ℂ)
  -- discrete as in MumfordTate.Realization.Post (inlined for cone cost)
  have : NumberField H.E := .mk
  have : Finite ((Sp H.E).pt ℂ) := Finite.of_equiv _ Sp.ptEquiv.symm
  have ho : IsOpen (q.pt ⁻¹' {t}) := (isOpen_discrete _).preimage q.continuous_pt
  have hc : IsClosed (q.pt ⁻¹' {t}) := (isClosed_discrete _).preimage q.continuous_pt
  exact ⟨ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,
    hc.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding⟩

public lemma offingLocal (H : Hall) : IsLocalHomeomorph (fun s => Sp.pt (H.eval s)) :=
  H.offingClopen.1.isLocalHomeomorph.comp H.covering.isLocalHomeomorph

end Hall

private lemma pt_offingEmbed (f : Hom H J) :
    Hall.offingEmbed ∘ f.pt = (Sp.map f.ψ).pt ∘ Hall.offingEmbed := by
  funext x
  dsimp only [Hall.offingEmbed, Function.comp]
  rw [Sp.map_pt, Sp.toRingHom_pt]
  rfl

public lemma Hom.offingPt (f : Hom H J) (e : f.ψ.Etale) :
    IsLocalHomeomorph f.pt := by
  refine IsLocalHomeomorph.of_comp ?_ J.offingClopen.1.isLocalHomeomorph f.pt.continuous
  rw [pt_offingEmbed]
  have : Etale (Sp.map f.ψ) := HasRingHomProperty.Spec_iff.mpr e
  exact (Sp.map f.ψ).isLocalHomeomorph_pt.comp H.offingClopen.1.isLocalHomeomorph

public lemma Hom.offingProper (f : Hom H J) (h : f.ψ.Finite) :
    IsProperMap f.pt := by
  refine isProperMap_of_comp_of_t2 f.pt.continuous J.offingClopen.2.continuous ?_
  rw [pt_offingEmbed]
  have : IsFinite (Sp.map f.ψ) := (IsFinite.SpecMap_iff _).mpr h
  exact (Sp.map f.ψ).isProperMap_pt.comp H.offingClopen.2.isProperMap

public lemma Pass.localHomeo (f : Pass H J) (e : f.ψ.Etale) :
    IsLocalHomeomorph f.lift := by
  refine IsLocalHomeomorph.of_comp ?_ J.covering.isLocalHomeomorph f.lift.continuous
  rw [show J.loc ∘ f.lift = f.pt ∘ H.loc from funext f.loc_lift]
  exact (f.offingPt e).comp H.covering.isLocalHomeomorph

public lemma Pass.onto (f : Pass H J) (e : f.ψ.Etale) (h : f.ψ.Finite) :
    Function.Surjective f.lift := by
  -- As in the criterion for finite étale covers homeo. Adapt here for cone cost.
  have c := (Curves.FinCovering.of_proper (f.offingProper h) (f.offingPt e)).covering
  obtain ⟨a, ⟨ea, fa⟩, -⟩ := c.existsUnique_continuousMap_lifts
    J.loc _ _ (f.loc_lift H.zero).symm
  obtain ⟨b, ⟨eb, pb⟩, -⟩ := H.covering.existsUnique_continuousMap_lifts a _ _ ea.symm
  have gb : f.lift ∘ b = _root_.id :=
    J.covering.eq_of_comp_eq (f.lift.continuous.comp b.continuous) continuous_id
      (funext fun z => ((f.loc_lift (b z)).trans (congrArg f.pt (congrFun pb z))).trans (congrFun fa z))
      (f.lift H.zero) (congrArg f.lift eb)
  exact fun z => ⟨_, congrFun gb z⟩

private lemma viaOffing {n : ℕ} {g : (Fin n → ℂ) → J.Mark} {x} (h : Glass g x)
    (f : Pass H J) (e : f.ψ.Etale) (s) (hs : f.lift s = g x) :
    ∃ u, Glass u x ∧ u x = s ∧ ∀ᶠ y in 𝓝 x, f.lift (u y) = g y := by
  -- cf. Glass.exists_lift
  have d := f.localHomeo e
  let L := d.localInverseAt s
  have hx : g x ∈ L.source := hs ▸ d.apply_self_mem_localInverseAt_source
  let u := L ∘ g
  have hu : ContinuousAt u x := (L.continuousAt hx).comp h.cont
  have he : f.lift ∘ u =ᶠ[𝓝 x] g :=
    (h.cont.eventually (L.open_source.mem_nhds hx)).mono fun _ hy =>
      d.apply_localInverseAt_of_mem hy
  refine ⟨u, ⟨hu, ?_⟩, (congrArg L hs.symm).trans d.localInverseAt_apply_self, he⟩
  suffices hol : HolAt (Hall.offingEval ∘ u) x from
    fun r => (regAt_pi'.mp (Sp.regAt_pt_iff.mp hol)).self_of_nhds r |>.analyticAt
  have : Etale (Sp.map f.ψ) := HasRingHomProperty.Spec_iff.mpr e
  have hc := H.offingLocal.continuous.continuousAt.comp hu
  apply (((Sp.map f.ψ).holIsoAt_pt _).holImmersionAt.regAt_comp_iff hc).mp
  have hg : HolAt (Hall.offingEval ∘ g) x :=
    Sp.regAt_pt_iff.mpr (regAt_pi'.mpr (h.eventually.mono fun _ hy r => holAt_iff.mpr (hy.hol r)))
  apply hg.congr
  filter_upwards [he] with y hy
  dsimp only [Function.comp, Hall.offingEval] at hy ⊢
  rw [← hy, Pass.eval_lift, Sp.map_pt, Sp.toRingHom_pt]

public theorem Glass.exists_pass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → J.Mark} {x} (h : Glass g x)
    (f : Pass H J) (e : f.ψ.Etale) (s) (hs : f.lift s = g x) :
    ∃ u, Glass u x ∧ u x = s ∧ ∀ᶠ y in 𝓝 x, f.lift (u y) = g y := by
  obtain ⟨n, t, p, portal, center⟩ := exists_portal (g x)
  obtain ⟨u, hu, eu, he⟩ := viaOffing portal.glass f e s (hs.trans center.symm)
  have ht : ∀ᶠ z in 𝓝 (g x), p (view t z) = z := center ▸ portal.target
  refine ⟨_, hu.comp_of_eq (h.views t) rfl, eu, ?_⟩
  filter_upwards [(h.views t).continuousAt.eventually he, h.cont.eventually ht] with y hy ey
  exact hy.trans ey

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
