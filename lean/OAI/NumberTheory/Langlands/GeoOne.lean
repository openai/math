module

public import OAI.NumberTheory.Langlands.Plaque.GeoPi
public import OAI.NumberTheory.Langlands.Plaques.WeightAction

/-!
# One active slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Filter Set MulOpposite _root_.Topology

variable {D E J K : Type*} [Group J] [Group K] [TopologicalSpace J] [TopologicalSpace K]
  [MulAction Jᵐᵒᵖ D] [MulAction Kᵐᵒᵖ E]

lemma pull_mem (P : Plaques J D) (Q : Plaques K E)
    (e : E → D) (j : K → J) (jc : Tendsto j (𝓝 1) (𝓝 1))
    (comm : ∀ k x, e (op k • x) = op (j k) • e x)
    (sm : ∀ s ∈ P.small, e ⁻¹' s ∈ Q.small)
    (x : BFun D) (hx : x ∈ P.weights) : pull e x ∈ Q.weights := by
  have mt : MapsTo (pull e) (P.simple : Set (BFun D)) Q.simple := by
    apply P.simple_le (Q.simple.comap (pull e).toLinearMap)
    intro s hs
    change pull e (ind s) ∈ Q.simple
    rw [pull_ind]
    exact Q.ind_mem_simple (sm _ hs)
  refine ⟨mt.closure (pull e).continuous hx.1, ?_⟩
  refine (jc.eventually hx.2).mono fun k hk => ?_
  ext d
  simpa [← comm] using congrArg (·.eval (e d)) hk

end OAI.NumberTheory.Langlands.Plaques

namespace OAI.NumberTheory.Langlands.Plaque.Geo.OK

open _root_.MeasureTheory Filter _root_.Topology Set MulOpposite

variable {J D H : Type} [Group J] [Group H] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [Nonempty D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]

set_option linter.unusedSectionVars false

variable {G : Geo J D H} {s t : Set D} {K : Subgroup J} (ok : G.OK)

include ok

local notation "W" => G.plaques.weights
local instance : MulAction (Unit → J)ᵐᵒᵖ (Unit → D) := piAction J D Unit

local notation "e" => Homeomorph.funUnique Unit D
local notation "u" => Homeomorph.funUnique Unit J

lemma one_measure :
    MeasurePreserving e (G.pi Unit).μ G.μ := by
  let := ok.prob
  exact measurePreserving_eval _ ()

lemma one_large :
    e ⁻¹' s ∈ (G.pi Unit).plaques.large ↔ s ∈ G.plaques.large := by
  rw [(ok.pi Unit).matches.large, ok.matches.large]
  have m := (e).toMeasurableEquiv.measurableEmbedding
  have mt : MeasurableSet (e ⁻¹' s) ↔ MeasurableSet s :=
    (e).toMeasurableEquiv.measurableSet_preimage
  have ft : (G.pi Unit).μ (frontier (e ⁻¹' s)) = G.μ (frontier s) := by
    rw [← Homeomorph.preimage_frontier,ok.one_measure.measure_preimage_emb m]
  have eq (t : Set D) : e ⁻¹' t = e ⁻¹' s ↔ t = s := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    ext d
    exact Set.ext_iff.mp h (fun _ => d)
  constructor
  · intro h
    refine ⟨⟨mt.mp h.measurableSet,ft ▸ h.null⟩,?_,?_⟩
    · intro v
      exact (eq _).mp (h.invariant (fun _ => v))
    · have tu : Tendsto (u).symm (𝓝 1) (𝓝 1) := (u).symm.continuous.tendsto 1
      exact (tu.eventually h.smooth).mono fun _ hj => (eq _).mp hj
  · intro h
    refine ⟨⟨mt.mpr h.measurableSet,ft.trans h.null⟩,?_,?_⟩
    · intro v
      exact (eq _).mpr (h.invariant (v ()))
    · have tu : Tendsto u (𝓝 1) (𝓝 1) := (u).continuous.tendsto 1
      exact (tu.eventually h.smooth).mono fun _ hj => (eq _).mpr hj

lemma one_mass (s : Set D) :
    (G.pi Unit).plaques.μ (e ⁻¹' s) = G.plaques.μ s := by
  rw [(ok.pi Unit).matches.μ, ok.matches.μ]
  simp only [Measure.real, ok.one_measure.measure_preimage_emb (e).toMeasurableEquiv.measurableEmbedding]

lemma one_small :
    e ⁻¹' s ∈ (G.pi Unit).plaques.small ↔ s ∈ G.plaques.small := by
  have h := ok.one_large (s := s)
  rw [(ok.pi Unit).matches.large,ok.matches.large] at h
  have c : IsCompact (closure (e ⁻¹' s)) ↔ IsCompact (closure s) := by
    rw [← Homeomorph.preimage_closure,Homeomorph.isCompact_preimage]
  rw [(ok.pi Unit).matches.small,ok.matches.small]
  exact ⟨fun g => ⟨h.mp g.1,c.mp g.2⟩, fun g => ⟨h.mpr g.1,c.mpr g.2⟩⟩

open Plaques

/-- Inserting a singleton slot type on weights. -/
def oneWeight : W ≃L[ℂ] (G.pi Unit).plaques.weights :=
  ContinuousLinearEquiv.equivOfInverse
    ((pull e).restrict
      (fun x hx => G.plaques.pull_mem _ e u ((u).continuous.tendsto _)
        (fun _ _ => rfl) (fun _ => ok.one_small.mpr) x hx))
    ((pull (e).symm).restrict
      (fun x hx => (G.pi Unit).plaques.pull_mem _ (e).symm (u).symm ((u).symm.continuous.tendsto _)
        (fun _ _ => rfl) (fun _ h => ok.one_small.mp (by simpa)) x hx))
    (fun _ => Subtype.ext (bfun_ext fun d => rfl))
    (fun x => Subtype.ext (bfun_ext fun d => congrArg x.val ((e).symm_apply_apply d)))

lemma oneWeight_apply (x : W) (d : Unit → D) :
    (ok.oneWeight x).val d = x.val (d ()) := rfl

lemma oneWeight_rep (j : Unit → J) (x : W) :
    ok.oneWeight (G.plaques.rep (j ()) x) =
      (G.pi Unit).plaques.rep j (ok.oneWeight x) :=
  Subtype.ext (bfun_ext fun _ => rfl)

lemma oneWeight_chip (hs : s ∈ G.plaques.small) :
    ok.oneWeight (G.plaques.chip hs) =
      (G.pi Unit).plaques.chip (ok.one_small.mpr hs) :=
  Subtype.ext (pull_ind _ _)

end OAI.NumberTheory.Langlands.Plaque.Geo.OK
