module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Stair

/-!
# Nested ultrafilter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter

variable {I : Type} (u : Ultrafilter I)

def nest : Ultrafilter (ℝ × I) :=
  (Ultrafilter.of atTop).bind fun r => u.map (Prod.mk r)

theorem nest_fst : Tendsto (fun p : ℝ × I => max 1 p.1) (nest u) atTop := by
  refine tendsto_atTop.2 fun a => ?_
  change ∀ᶠ r in (Ultrafilter.of atTop : Ultrafilter ℝ), ∀ᶠ _ in (u : Filter I), a ≤ max 1 r
  exact ((eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)).mono fun r h =>
    Eventually.of_forall (fun _ => le_max_of_le_right h)

theorem nest_lim {X : Type} {f : ℝ × I → X} {l : Filter X}
    (h : ∀ r, Tendsto (fun i => f (r,i)) u l) :
    Tendsto f (nest u) l := by
  intro s hs
  change ∀ᶠ r in (Ultrafilter.of atTop : Ultrafilter ℝ), ∀ᶠ i in u, f (r,i) ∈ s
  exact Eventually.of_forall fun _ => h _ hs

theorem nest_snd : Tendsto (fun p : ℝ × I => p.2) (nest u) u :=
  nest_lim _ (fun _ => tendsto_id)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
