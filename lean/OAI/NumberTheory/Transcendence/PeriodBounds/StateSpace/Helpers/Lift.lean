module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close

/-!
# Passing from the backdrop to the pad
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit] {A : Arena} {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

lemma dist_val (x y : StateSpace A t ι) : dist x.val y.val = dist x y := rfl

def valLoop (u : C(Circle, StateSpace A t ι)) : C(Circle, AmbientSpace A t ι) :=
  ⟨_, isometry_val.continuous.comp u.continuous⟩

lemma val_wCenter (u : C(Circle, StateSpace A t ι)) : (wCenter u).val = wCenter (valLoop u) :=
  wMap_val.map _ _ fun _ => rfl

lemma continuous_iff_val {X : Type*} [TopologicalSpace X] {f : X → StateSpace A t ι} :
    Continuous f ↔ Continuous (fun x => (f x).val) := isometry_val.isEmbedding.continuous_iff

lemma wMap_of_val {X : Type*} [MetricSpace X] [WSpace X] {f : X → StateSpace A t ι}
    (h : WMap (val ∘ f)) : WMap f where
  continuous := continuous_iff_val.mpr h.continuous
  map u v huv := ext (by rw [val_wCenter]; exact h.map _ _ fun z => congrArg _ (huv z))

variable [CoreLaw] [A.FlagInterpolation] [A.Fold]

lemma val_map {t' : Therm} {f : StateSpace A t ι → AmbientSpace A t' κ} (hc : Continuous f)
    (h : ∀ x, x.Localized → (f x).Localized) (x : StateSpace A t ι) :
    (ofVal (f x)).val = f x :=
  val_ofVal (closure_minimal (t := f ⁻¹' carrier A t' κ)
    (fun x hx => (h x hx).mem) (body.closed.preimage hc) (dense_localized x))

lemma val_map₂ {t' : Therm} {ν : Type} [Finite ν]
    {f : StateSpace A t ι × StateSpace A t κ → AmbientSpace A t' ν} (hc : Continuous f)
    (h : ∀ x y, x.Localized → y.Localized → (f (x,y)).Localized)
    (x : StateSpace A t ι) (y : StateSpace A t κ) :
    (ofVal (f (x,y))).val = f (x,y) :=
  val_ofVal (closure_minimal (t := f ⁻¹' carrier A t' ν)
    (fun _ p => (h _ _ p.1 p.2).mem) (body.closed.preimage hc)
    ((dense_localized.prod dense_localized) (x,y)))

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
