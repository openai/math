module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive

/-!
# Finite reduction for books
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter
variable {D : Type}

def restrictBook (B : Book D) (s : Finset B.I) : Book D :=
  { B with
    I := (s : Set B.I)
    K := {k : B.K // B.i k ∈ s ∧ B.j k ∈ s}
    i := fun k => ⟨B.i k.val,k.property.1⟩
    j := fun k => ⟨B.j k.val,k.property.2⟩
    cluster := fun i => B.cluster i.val
    f := fun k => B.f k.val
    read := fun k => B.read k.val }

private theorem cone_support {B : Book D} {l p r : B.Prices} {m}
    {f g h} {t} (h₀ : ObsCone t (B.Obs l p r m) f g h) :
    ∀ᶠ s in atTop, ObsCone t ((restrictBook B s).Obs l p r m) f g h := by
  classical
  induction h₀ with
  | aff a b => exact .of_forall (fun _ => .aff a b)
  | add _ _ a b => exact (a.and b).mono (fun _ h => .add h.1 h.2)
  | smul hc _ a => exact a.mono (fun _ h => .smul hc h)
  | basic h =>
    cases h with
    | price c i h =>
      exact .of_forall fun s =>
        .basic (@Book.Obs.price _ (restrictBook B s) l p r m c i h)
    | read c k h =>
      filter_upwards [eventually_ge_atTop {B.i k, B.j k}] with s hs
      exact .basic (@Book.Obs.read _ (restrictBook B s) l p r m c ⟨k, hs (by simp), hs (by simp)⟩ h)

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D}


private theorem restrict_rep (h : B.Represents E) (s : Finset B.I) :
    (restrictBook B s).Represents E where
  positive := h.positive
  distinct k e := h.distinct k.val (congrArg Subtype.val e)
  test k := h.test k.val
  avoids k := h.avoids k.val
  past k := h.past k.val
  continuous k := h.continuous k.val
  calls z hz _ _ e _ _ f c := h.calls z hz (e.trans (Function.Embedding.subtype _))
    (fun i => ⟨(f i).k.val, (f i).i, (f i).j, congrArg Subtype.val (f i).source,
      congrArg Subtype.val (f i).target⟩) c

theorem adaptive_of_finite
    (h : ∀ (B : Book D), Finite B.I → B.Represents E → B.Comparison) :
    E.Adaptive := by
  classical
  intro B hr t ht l p r hp ι _ _ f g k hk
  obtain ⟨s,h₁,h₂⟩ := (Eventually.and
    (eventually_all.mpr (fun i => cone_support (hp.causal i)))
    (eventually_all.mpr (fun i => cone_support (hk i)))).exists
  exact h (restrictBook B s) (inferInstanceAs (Finite (s : Set B.I))) (restrict_rep hr s)
    t ht l p r ⟨hp.left,hp.mid,hp.right,h₁⟩ f g k h₂

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
