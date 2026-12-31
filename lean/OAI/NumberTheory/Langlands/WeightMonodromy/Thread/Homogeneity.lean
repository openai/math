module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Split
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Polygon

/-! # Homogeneity on anchored raw points -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Filter

variable {K : Type} [Field K] {T : Thermal K}

/-- The presentations use only fixed finitely many sites. -/
def Thermal.Raw.Anchored {A} (x : T.Raw A) : Prop :=
  ∃ s : Finset Space, ∀ᶠ i in omega.f, ∀ t, (x.dn i t).support ⊆ s ∧ (x.up i t).support ⊆ s

lemma Thermal.Raw.Anchored.supported {A} {x : T.Raw A} (h : x.Anchored) : x.Supported := by
  obtain ⟨s,hs⟩ := h
  have hnorm : ∀ᶠ i in omega.f, ∀ z ∈ s, ‖z‖ ≤ Real.sqrt i.s :=
    (s.eventually_all).mpr fun z _ => (Real.tendsto_sqrt_atTop.comp tendsto_s).eventually (eventually_ge_atTop _)
  filter_upwards [hs, sites_cover (fun _ _ => s), hnorm] with i hi hc hn t
  have h' : s ⊆ i.sites := fun z hz => hc z hz (hn z hz)
  exact ⟨(hi t).1.trans h', (hi t).2.trans h'⟩

/-- API assumption. -/
class HomogeneityAPI : Prop where
  anchored_test : ∀ {K} [Field K] (T : Thermal K) {A} (m : LMS.Test A),
    (T.test m).Anchored
  anchored_polygon : ∀ {K} [Field K] (T : Thermal K) A P, (T.polygon A P).Anchored
  anchored_act : ∀ {K} [Field K] {T : Thermal K} {A B} {x : T.Raw A},
    x.Anchored → ∀ e : A.Iso B, (x.act e).Anchored
  anchored_shift : ∀ {K} [Field K] {T : Thermal K} {A} {x : T.Raw A},
    x.Anchored → ∀ c, (x.shift c).Anchored
  anchored_mul : ∀ {K} [Field K] {T : Thermal K} {A B} {x : T.Raw A} {y : T.Raw B},
    x.Anchored → y.Anchored → (x.mul y).Anchored
  homogeneous : ∀ {K} [Field K] {T : Thermal K} (M : Model T),
    T.Single → T.Homogeneous →
    ∀ {A} {x y : T.Raw A}, x.Good → y.Good → x.Anchored → y.Anchored →
    ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      dist (interp 0 (M.pt x) t) (interp 0 (M.pt y) t) = t * dist (M.pt x) (M.pt y)

alias Thermal.anchored_test := HomogeneityAPI.anchored_test
alias Thermal.anchored_polygon := HomogeneityAPI.anchored_polygon
alias Thermal.Raw.Anchored.act := HomogeneityAPI.anchored_act
alias Thermal.Raw.Anchored.shift := HomogeneityAPI.anchored_shift
alias Thermal.Raw.Anchored.mul := HomogeneityAPI.anchored_mul
alias Model.homogeneous := HomogeneityAPI.homogeneous

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
