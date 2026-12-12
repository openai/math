module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ResultsDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.MumfordTate.G.Tests
import OAI.NumberTheory.Transcendence.MumfordTate.G.Relations
import OAI.NumberTheory.Transcendence.MumfordTate.G.AbsTransport
import OAI.NumberTheory.Transcendence.MumfordTate.G.Torsor
import OAI.NumberTheory.Transcendence.MumfordTate.G.Component
import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed

/-!
# Comparison implies further conclusions

Assembly step proving `ResultsTheorem`. In particular given comparison,
absoluteness reduces to the basic MT interpretation theorem.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups MumfordTate

namespace MumfordTate.G

/-- Auxiliary input: basic MT interpretation. -/
class MTInterpretation : Prop where
  hodge {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) (v) :
    M.IsHodge v ↔ IsRationalPoint ℚ v ∧ ∀ g ∈ M.mt, g.val *ᵥ v = v
  sub {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) (U) :
    M.IsSub U ↔ DefinedOver ℚ (SetLike.coe U) ∧ ∀ g ∈ M.mt, MatStable g.val U
  endo {n : Type} [DecidableEq n] [Fintype n] (M : MHS n) (f) :
    M.IsHom M f ↔ IsRationalPoint ℚ f ∧ ∀ g ∈ M.mt, f * g.val = g.val * f
  line {K : IntermediateField ℚ ℂ} {I : Type} {n : Type} [DecidableEq n] [Fintype n]
      {X : RSys K I n} {h : HT → I} : X.IsMHS h → X.TateOnLines h

end MumfordTate.G

open MumfordTate.G

variable {geo : GeoPred} {t : Sys ⊥ Unit}
variable {K L : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
variable {X : Sys K n}

namespace Groups.RSys.HasMHS

variable [MTInterpretation] {M : MHS n} (h : X.HasMHS RI.hod M)
include h

lemma mt_hodge_test (v) : M.IsHodge v ↔
    IsRationalPoint ℚ v ∧ ∀ g ∈ X.mt RI.hod, g.val *ᵥ v = v := by
  rw [h.mt_eq, MTInterpretation.hodge]

lemma mt_sub_test (U) : M.IsSub U ↔
    DefinedOver ℚ (SetLike.coe U) ∧ ∀ g ∈ X.mt RI.hod, MatStable g.val U := by
  rw [h.mt_eq, MTInterpretation.sub]

end Groups.RSys.HasMHS

namespace MumfordTate

variable [MTInterpretation]

lemma SysConjugate.absolute {σ : GalC} {Y : Sys L n} {c}
    (h : SysConjugate geo σ X Y c) (hp : ComparisonAll geo) :
    X.Absolute σ Y c where
  transport := h.transport hp
  adic := h.adic hp.etale_bot
  intertwine := h.intertwine hp.etale_bot
  vector hM hN v hv :=
    let ⟨hr, hs⟩ := (hM.mt_hodge_test _).mp hv
    let ⟨hr', hs', e⟩ := (h.transport hp).vector hr hs
    ⟨_, (hN.mt_hodge_test _).mpr ⟨hr', hs'⟩, e⟩
  subspace hM hN U hU := by
    obtain ⟨hr, hs⟩ := (hM.mt_sub_test _).mp hU
    obtain ⟨hr', hs', hd, he⟩ := (h.transport hp).subspace hr hs
    refine ⟨_, (hN.mt_sub_test _).mpr ⟨hr', hs'⟩, ?_, he⟩
    rw [← hd]
    rfl

namespace ComparisonAll

lemma absoluteness (hp : ComparisonAll geo) (hc : GeoClosed geo) : AbsolutenessAll geo := by
  intro σ K L _ _ hs
  exact {
    tensorClosed := SysConjugate.tensorClosed (hc.tens ⊥) σ
    exists_conjugate := hp.exists_conjugate hc hs
    spec h := ⟨h.geo_left hc, h.geo_right hc, h.absolute hp⟩
    hom h h' _ hf := ⟨_, h.matchedHom h' hp hc hs hf⟩
  }

variable [NumberField K]

lemma comparisonResults [StructureTheory] (hp : ComparisonAll geo)
    (hb : Basic geo t) (hx : geo K X) : X.ComparisonResults := by
  have h := hp X hx
  exact {
    toComparison := h
    components := h.componentComparison
    period := h.torsorComparison
    vectors hm v := h.vectorTests v (hm.mt_hodge_test v)
    subspaces hm U := h.subspaceTests U (hm.mt_sub_test U)
    endomorphisms hm f := h.endomorphismTests f (by rw [hm.mt_eq, MTInterpretation.endo])
    semisimple w hw ℓ := h.toArithmeticComparison.semisimple
      (hb.polarizable X hx w hw).reductive ℓ
  }

lemma isHodgeTensor_iff (hp : ComparisonAll geo) (hc : GeoClosed geo) (hx : geo K X)
    (e v) :
    X.IsHodgeTensor e v ↔ ((X.restrict qbar RI.hod).eval e).IsInvariant v := by
  have he := hp _ ((hc.tens K).eval hx e)
  change _ ↔ ((X.eval e).restrict qbar RI.hod).IsInvariant _
  rw [RSys.isInvariant_iff_group, he.group_restrict_qbar]
  obtain ⟨M, hm⟩ := he.mhs
  exact ⟨fun ⟨_, h, hv⟩ => (h.mt_hodge_test _).mp hv,
    fun hv => ⟨M, hm, (hm.mt_hodge_test _).mpr hv⟩⟩

lemma relations [Chevalley] [TensorEquationTheorem] (hp : ComparisonAll geo)
    (hb : Basic geo t) (hx : geo K X) : X.Relations (t.base bot_le) := by
  have hs := (hb.tens K).sum hx (hb.base hb.tate bot_le)
  have h := hp _ hs
  have ht : (t.base (show ⊥ ≤ K from bot_le)).TateAction RI.hod := hb.tateAction
  exact (h.tensorRelations
    (RSys.vectorChevalley_mt ht (fun e =>
      MTInterpretation.line (hp _ ((hb.tens K).eval hs e)).mhs))
    (hp.isHodgeTensor_iff hb.toGeoClosed hs)).relations (hp _ hx) h

end ComparisonAll

end MumfordTate

namespace MumfordTate.G

theorem ResultsTheorem.assemblyStep
    [MTInterpretation] [Chevalley] [StructureTheory] [TensorEquationTheorem] :
    ResultsTheorem := by
  intro geo t hb hp
  exact {
    comparison := fun _ hx => hp.comparisonResults hb hx
    absolute := hp.absoluteness hb.toGeoClosed
    relations := fun _ hx => hp.relations hb hx
  }

end MumfordTate.G
end OAI.NumberTheory.Transcendence
