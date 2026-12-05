module

public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Localization.HolonomyFrameDef
import OAI.Yamabe.Localization.Holonomy
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.ChartCalculus

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

public section

/-! # Frame tests: pullback and re-framing -/

namespace Yamabe.Localization.Holonomy
open scoped Yamabe.NormedInstances
open Manifolds Monopole
open Set

namespace FrameTest
variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X ⊤] [FiniteDimensional ℝ E]
variable {Y F : Type} [TopologicalSpace Y] [Space Y] [Model Y F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y ⊤] [FiniteDimensional ℝ F]
variable {T : FrameTest X Y} {B : Bundle X SpinGaugeGroup} {z : Configuration X}

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [RegularModel Y ⊤] [FiniteDimensional ℝ F] in
theorem θ_apply (T : FrameTest X Y) (σ : Solder X E4) (y : Y) (v : F) :
    T.θ σ y v =
      SO4.gl (SpinGaugeGroup.rot (T.k y)) (σ (T.f y) (diffWithin T.f T.dom y v)) := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Regular.configuration (ht : T.Regular B) (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z) :
    (1 : Bundle Y SpinGaugeGroup).SmoothConfigOn ⊤ (T.configuration B z) T.dom :=
  ((Bundle.smoothConfigOn_univ.mpr hz).pullWithin ht.ud uniqueDiffOnLeaves_univ (ht.so.of_le le_top)
    (mapsTo_univ ..) ((hB.of_le le_top).regularOn)).actWithin ht.ud
    ((hB.pull_smoothOn ht.so).of_le le_top) Bundle.regularOn_one (ht.ho.of_le le_top)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Regular.configuration_univ (ht : T.Regular B) (hu : T.dom = univ)
    (hB : B.Regular ⊤) (hz : B.SmoothConfig ⊤ z) :
    (1 : Bundle Y SpinGaugeGroup).SmoothConfig ⊤ (T.configuration B z) := by
  have h := ht.configuration hB hz
  rwa [hu, Bundle.smoothConfigOn_univ] at h

section pull

variable {Z D : Type} [TopologicalSpace Z] [Space Z] [Model Z D]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [RegularModel Z ⊤] [FiniteDimensional ℝ D]
variable {p : Z → Y} {s : Set Z}

omit [RegularModel Y ⊤] [FiniteDimensional ℝ F] [RegularModel Z ⊤] [FiniteDimensional ℝ D] in
theorem Regular.pullW (ht : T.Regular B) (hs : UniqueDiffOnLeaves s) (hp : SmoothOn ⊤ p s)
    (hm : MapsTo p s T.dom) :
    (T.pullW p s).Regular B :=
  ⟨hs, ht.so.comp hp hm, ht.ho.pull hp hm⟩

omit [RegularModel Y ⊤] [FiniteDimensional ℝ F] [FiniteDimensional ℝ D] in
theorem Regular.pull (ht : T.Regular B) (hp : Smooth ⊤ p) (hm : ∀ y, p y ∈ T.dom) :
    (T.pull p).Regular B :=
  ht.pullW uniqueDiffOnLeaves_univ hp.smoothOn (fun _ _ => hm _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ D] in
theorem Regular.configuration_pullW (ht : T.Regular B) (hs : UniqueDiffOnLeaves s)
    (hp : SmoothOn ⊤ p s) (hm : MapsTo p s T.dom) (z : Configuration X) :
    EqOn ((T.pullW p s).configuration B z) (Configuration.pullW p (T.configuration B z) s) s := by
  intro u hu
  have hu' := hm hu
  have du := (hp u hu).of_le (le_top (a := (1:ℕ∞)))
  refine Eq.trans ?_ (Bundle.pullWithin_actWithin hu hs ht.ud du hm
    ((ht.ho _ hu').of_le le_top) _).symm
  exact Bundle.actWithin_congr hu (Filter.EventuallyEq.refl ..)
    (Configuration.pullW_comp hu hs ht.ud ((ht.so _ hu').of_le le_top) du hm z)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ D] in
theorem Regular.configuration_pull (ht : T.Regular B) (hp : Smooth ⊤ p) (hm : ∀ y, p y ∈ T.dom)
    (z : Configuration X) :
    (T.pull p).configuration B z = Configuration.pull p (T.configuration B z) :=
  funext fun u => ht.configuration_pullW uniqueDiffOnLeaves_univ hp.smoothOn (fun _ _ => hm _) z (mem_univ u)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem Regular.θ_pullW (ht : T.Regular B) (hs : UniqueDiffOnLeaves s) (hp : SmoothOn ⊤ p s)
    (hm : MapsTo p s T.dom) (σ : Solder X E4) :
    EqOn ((T.pullW p s).θ σ) (Solder.pullWithin p s (T.θ σ)) s := by
  intro u hu
  ext1 v
  rw [θ_apply]
  change SO4.gl _ (σ _ (diffWithin (T.f ∘ p) s u v)) = _
  rw [diffWithin_comp hu hs ((ht.so _ (hm hu)).of_le le_top)
    ((hp _ hu).of_le le_top) hm]
  rfl

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem Regular.θ_pull (ht : T.Regular B) (hp : Smooth ⊤ p) (hm : ∀ y, p y ∈ T.dom)
    (σ : Solder X E4) :
    (T.pull p).θ σ = Solder.pull p (T.θ σ) :=
  funext fun u => ht.θ_pullW uniqueDiffOnLeaves_univ hp.smoothOn (fun _ _ => hm _) σ (mem_univ u)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ D] in
theorem Regular.holonomy_pullW (ht : T.Regular B) (hs : UniqueDiffOnLeaves s)
    (hp : SmoothOn ⊤ p s) (hm : MapsTo p s T.dom)
    {γ : ℝ → Z} (hγ : SmoothOn 1 γ (Icc 0 1)) (hsγ : MapsTo γ (Icc 0 1) s) (z : Configuration X) :
    (T.pullW p s).holonomy B z γ = T.holonomy B z (p ∘ γ) := by
  refine Eq.trans ?_ (Holonomy.holonomy_pullW hs (hp.of_le le_top) hγ hsγ (T.configuration B z).A)
  apply Holonomy.holonomy_eq_of_eqOn hsγ
  intro u hu
  exact congrArg Prod.fst (ht.configuration_pullW hs hp hm z hu)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ D] in
theorem Regular.holonomy_pull (ht : T.Regular B) (hp : Smooth ⊤ p) (hm : ∀ y, p y ∈ T.dom)
    {γ : ℝ → Z} (hγ : SmoothOn 1 γ (Icc 0 1)) (z : Configuration X) :
    (T.pull p).holonomy B z γ = T.holonomy B z (p ∘ γ) :=
  ht.holonomy_pullW uniqueDiffOnLeaves_univ hp.smoothOn (fun _ _ => hm _) hγ (mapsTo_univ ..) z

end pull

section reframe

variable {h : Y → SpinGaugeGroup}

omit [RegularModel Y ⊤] [FiniteDimensional ℝ F] in
theorem Regular.reframe (ht : T.Regular B) (hh : SmoothOn ⊤ h T.dom) :
    (T.reframe h).Regular B :=
  ⟨ht.ud, ht.so, (Bundle.smoothBundleMapOn_one_left.mpr (Bundle.smoothFrameOn_one.mpr hh)).mul ht.ho⟩

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Regular.configuration_reframe (ht : T.Regular B) (hh : SmoothOn ⊤ h T.dom)
    (hB : B.Regular ⊤) (z : Configuration X) :
    EqOn ((T.reframe h).configuration B z) ((1 : Bundle Y SpinGaugeGroup).actWithin 1 h (T.configuration B z) T.dom) T.dom := by
  intro y hy
  have h' := Bundle.smoothBundleMapOn_one_left.mpr (Bundle.smoothFrameOn_one.mpr hh)
  exact Bundle.actWithin_mul hy ht.ud ((hB.pull_smoothOn ht.so _ hy).of_le le_top)
    Bundle.regularWithin_one Bundle.regularWithin_one ((ht.ho _ hy).of_le le_top)
    ((h' _ hy).of_le le_top) _

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem Regular.configuration_reframe_univ (ht : T.Regular B) (hu : T.dom = univ) (hh : Smooth ⊤ h)
    (hB : B.Regular ⊤) (z : Configuration X) :
    (T.reframe h).configuration B z = (1 : Bundle Y SpinGaugeGroup).act 1 h (T.configuration B z) := by
  have hv := ht.configuration_reframe hh.smoothOn hB z
  rw [hu] at hv
  exact funext fun y => hv (mem_univ y)

omit [RegularModel X ⊤] [FiniteDimensional ℝ E] [RegularModel Y ⊤] [FiniteDimensional ℝ F] in
theorem θ_reframe (T : FrameTest X Y) (h : Y → SpinGaugeGroup) (σ : Solder X E4)
    (y : Y) (v : F) :
    (T.reframe h).θ σ y v = SO4.gl (SpinGaugeGroup.rot (h y)) (T.θ σ y v) := by
  rw [θ_apply, θ_apply, show (T.reframe h).k y = h y * T.k y from rfl, map_mul, map_mul]
  rfl

end reframe

end FrameTest

end Yamabe.Localization.Holonomy

end
end
end OAI
