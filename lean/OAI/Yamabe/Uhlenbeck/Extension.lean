module

public import OAI.Yamabe.Uhlenbeck.DiscreteSingularities
public import OAI.Yamabe.Uhlenbeck.LimitFrames
public import OAI.Yamabe.Uhlenbeck.AugmentedDefs
public import OAI.Yamabe.Manifolds.FilterLimit.Space
public import OAI.Yamabe.Manifolds.HalfSpaceChart
import OAI.Yamabe.Uhlenbeck.ExtendConfiguration
import OAI.Yamabe.Uhlenbeck.LimitTransportCore
import OAI.Yamabe.Uhlenbeck.Augmented
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-! Extending monopole data from a dense open set. -/

public section

namespace Yamabe.Uhlenbeck.Compactness
open Extension Manifolds Monopole Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-! ## Packing and repacking slices (raw bundle data) -/

section

variable {T X G H : Type} {ρ : G → H}

/-- Replace one slice of a bundle by new data. -/
private theorem replace_bundle {B : Bundle (T × X) G} {C : Bundle X G} {t : T}
    (h : C.push ρ = (B.push ρ).pull (Prod.mk t)) :
    ∃ D : Bundle (T × X) G,
      D.push ρ = B.push ρ ∧
      D.pull (Prod.mk t) = C ∧
      ∀ p : T × X, (p.1 = t → C.frame p.2 = (B.pull (Prod.mk t)).frame p.2) →
        D.frame p = B.frame p := by
  classical
  refine ⟨⟨fun p q =>
    if p.1 = t ∧ q.1 = t then C.frame p.2 q.2 else B.frame p q⟩, ?_, ?_, ?_⟩
  · ext p q
    simp only [Bundle.frame_push]
    split
    · rcases p with ⟨_, x⟩
      rcases q with ⟨_, y⟩
      rename_i e
      simp only at e
      rcases e with ⟨rfl, rfl⟩
      exact congrArg (fun D => D.frame x y) h
    · rfl
  · ext; simp
  · rintro ⟨a, x⟩ he
    funext ⟨b, y⟩
    simp only
    split
    · rename_i e
      rcases e with ⟨rfl, rfl⟩
      exact congrFun (he rfl) y
    · rfl

/-- Replace one slice of a field by new data. -/
private theorem replace_field (f : T × X → G) (g : X → G) (t : T) :
    ∃ h : T × X → G,
      h ∘ Prod.mk t = g ∧
      ∀ p : T × X, (p.1 = t → g p.2 = f p) → h p = f p := by
  classical
  refine ⟨fun p => if p.1 = t then g p.2 else f p, ?_, ?_⟩
  · funext x; simp
  · intro p e
    dsimp only
    split
    · exact e ‹_›
    · rfl

/-- Pack bundle data, respecting projection and the prescribed slices. -/
private theorem pack_bundle {I : Type} {l : Filter I}
    (hρ : Function.Surjective ρ)
    {P : Bundle (FilterLimit l × X) H} {B : I → Bundle X G}
    (h : ∀ i, (B i).push ρ = P.pull (Prod.mk (.at i))) :
    ∃ D : Bundle (FilterLimit l × X) G,
      D.push ρ = P ∧
      ∀ i, D.pull (Prod.mk (.at i)) = B i := by
  classical
  have aux (p q : FilterLimit l × X) :
      ∃ g, ρ g = P.frame p q ∧
        ∀ i, p.1 = .at i → q.1 = .at i → g = (B i).frame p.2 q.2 := by
    rcases p with ⟨a, x⟩
    rcases q with ⟨b, y⟩
    simp only
    by_cases e : ∃ i, a = .at i ∧ b = .at i
    · obtain ⟨i, rfl, rfl⟩ := e
      refine ⟨_, congrArg (fun D => D.frame x y) (h i), ?_⟩
      intro j he _
      rw [← FilterLimit.at_injective he]
    · obtain ⟨g, hg⟩ := hρ (P.frame (a, x) (b, y))
      exact ⟨g, hg, fun i ha hb => (e ⟨i, ha, hb⟩).elim⟩
  choose f hf h using aux
  refine ⟨⟨f⟩, ?_, fun i => ?_⟩
  · ext; exact hf _ _
  · ext; exact h _ _ i rfl rfl

end

variable {X E : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  [FiniteDimensional ℝ E] [RegularModel X ⊤]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)}
  {I : Type} {U : Ultrafilter I} {l : Filter I}

local notation "F" => FilterLimit (U : Filter I) × X

/-! ## Augmented systems -/

private theorem extend_general {s u : Set X}
    (hs : IsOpen s) (hu : IsOpen u)
    (hd : s ⊆ closure u) (ho : u ⊆ s)
    (can : CanGlue SpinGaugeGroup s u)
    {P : Bundle X SO4} (hP : P.RegularOn ⊤ s)
    {q : AugmentedEquation X W} (hq : q.RegularBackgroundOn P ρ s)
    {B : Bundle X SpinGaugeGroup} (hrot : B.rotationBundle = P)
    {z : Configuration X} {y : X → W}
    (h : q.Solves B ρ z y u)
    (hl : ∀ x ∈ s \ u, AugmentedLimitFrame B ρ z y u x) :
    ∃ (B' : Bundle X SpinGaugeGroup) (z' : Configuration X) (y' : X → W),
      B'.rotationBundle = P ∧ q.Solves B' ρ z' y' s ∧
      ∀ x ∉ s \ u, B'.frame x = B.frame x ∧ z' x = z x ∧ y' x = y x := by
  subst P
  obtain ⟨B', z', y', hr, hreg, e⟩ := extend_config hs hu hd ho can
    (fun _ hx => h.b.regularAt (hu.mem_nhds hx))
    (fun _ hx => hP.regularAt (hs.mem_nhds hx))
    (fun _ hx => (Bundle.smoothConnectionWithin_of_mem_nhds (hs.mem_nhds hx)).mp (hq.equation.alpha _ hx))
    (fun _ hx => h.conf.smoothConfigAt (hu.mem_nhds hx))
    (fun _ hx => h.aux.smoothSectionAt (hu.mem_nhds hx)) hl
  refine ⟨B', z', y', hr, ?_, e⟩
  have eu (x) (hx : x ∈ u) := e x (fun h => h.2 hx)
  have h' := h.congr hu (hq.mono hu ho) hr
    (fun x hx _ _ => congrFun (eu x hx).1 _)
    (fun x hx => (eu x hx).2.1) (fun x hx => (eu x hx).2.2)
  exact AugmentedEquation.solves_of_dense hs
    (fun x hx => (hreg x hx).1.regularWithin) (by rwa [hr])
    (fun x hx => (Bundle.smoothConfigWithin_iff_smoothConfigAt (hs.mem_nhds hx)).mpr (hreg x hx).2.1)
    (fun x hx => (hreg x hx).2.2.smoothSectionWithin)
    hd h'.zero

/-- Extend bundle and solution across the limit leaf wherever
limiting frames exist locally. -/
theorem extend_cloud_aug [Unparameterized X] {s : Set F} (hs : IsOpen s)
    (hf : ∀ x, (.limitPoint, x) ∈ s → BoundaryChartAt ⊤ x)
    {P : Bundle F SO4} (hP : P.RegularOn ⊤ s)
    {q : AugmentedEquation F W} (hq : q.RegularBackgroundOn P ρ s)
    {B : Bundle F SpinGaugeGroup} (hrot : B.rotationBundle = P)
    {z : Configuration F} {y : F → W}
    (h : q.Solves B ρ z y (regularSlices s))
    (hl : ∀ x, (.limitPoint, x) ∈ s → AugmentedLimitFrame B ρ z y (regularSlices s) (.limitPoint, x)) :
    ∃ (B' : Bundle F SpinGaugeGroup) (z' : Configuration F) (y' : F → W),
      B'.rotationBundle = P ∧ q.Solves B' ρ z' y' s ∧
      ∀ p : F, p.1 ≠ .limitPoint → B'.frame p = B.frame p ∧ z' p = z p ∧ y' p = y p := by
  obtain ⟨B', z', y', hr, h', e⟩ := extend_general hs (regularSlices_open hs)
    (subset_closure_regularSlices hs) regularSlices_subset
    (canGlue_of_fillable _ hs (fillable_cloud hs hf))
    hP hq hrot h (by
      rintro ⟨t, x⟩ hx
      have ht : t = .limitPoint := Classical.byContradiction (fun e => hx.2 ⟨hx.1, e⟩)
      subst t
      exact hl x hx.1)
  exact ⟨B', z', y', hr, h', fun p hp => e p (fun h => h.2 ⟨h.1, hp⟩)⟩

/-- Extend across isolated punctures. -/
theorem extend_punct [T1Space X] {s D : Set X} (hs : IsOpen s)
    (hf : D.Finite) (hd : s ⊆ closure (s \ D))
    {P : Bundle X SO4} (hP : P.RegularOn ⊤ s)
    {q : AugmentedEquation X W} (hq : q.RegularBackgroundOn P ρ s)
    {B : Bundle X SpinGaugeGroup} (hrot : B.rotationBundle = P)
    {z : Configuration X} {y : X → W}
    (h : q.Solves B ρ z y (s \ D))
    (hl : ∀ x ∈ s ∩ D, AugmentedLimitFrame B ρ z y (s \ D) x) :
    ∃ (B' : Bundle X SpinGaugeGroup) (z' : Configuration X) (y' : X → W),
      B'.rotationBundle = P ∧ q.Solves B' ρ z' y' s ∧
      ∀ p ∉ s ∩ D, B'.frame p = B.frame p ∧ z' p = z p ∧ y' p = y p := by
  have eq : s \ (s \ D) = s ∩ D := by ext; simp
  rw [← eq] at hl ⊢
  exact extend_general hs (hs.sdiff hf.isClosed) hd sdiff_subset
    (canGlue_of_finite _ hs hf) hP hq hrot h hl

/-! ## Non-augmented systems and relative gauges -/

/-- Extend across the limit leaf, non-augmented version. -/
theorem extend_cloud [Unparameterized X] {s : Set F} (hs : IsOpen s)
    (hf : ∀ x, (.limitPoint, x) ∈ s → BoundaryChartAt ⊤ x)
    {P : Bundle F SO4} (hP : P.RegularOn ⊤ s)
    {q : Equation F} (hq : q.RegularBackgroundOn P s)
    {B : Bundle F SpinGaugeGroup} (hrot : B.rotationBundle = P)
    {z : Configuration F}
    (hb : B.RegularOn ⊤ (regularSlices s)) (hz : B.SmoothConfigOn ⊤ z (regularSlices s))
    (he : Set.EqOn (q.operator B z) 0 (regularSlices s))
    (hl : ∀ x, (.limitPoint, x) ∈ s → LimitFrame B z (regularSlices s) (.limitPoint, x)) :
    ∃ (B' : Bundle F SpinGaugeGroup) (z' : Configuration F),
      B'.rotationBundle = P ∧ B'.RegularOn ⊤ s ∧ B'.SmoothConfigOn ⊤ z' s ∧ Set.EqOn (q.operator B' z') 0 s ∧
      ∀ p : F, p.1 ≠ .limitPoint → B'.frame p = B.frame p ∧ z' p = z p := by
  subst P
  have hqa := AugmentedEquation.goodOn_plain hs hP hq
  have hu := regularSlices_open hs
  have hs0 := AugmentedEquation.solves_plain (q := q) hu hb (hqa.mono hu regularSlices_subset).equation hz (fun x hx => he hx)
  obtain ⟨B', z', y', hr, h', e⟩ := extend_cloud_aug hs hf hP hqa rfl hs0 (by
    intro x hx
    obtain ⟨k, w, hw, he⟩ := hl x hx
    refine ⟨k, w, 0, hw, smoothAt_const, he.mono ?_⟩
    rintro a ⟨ha, hr, hz⟩
    exact ⟨ha, hr, hz, map_zero _⟩)
  exact ⟨B', z', hr, h'.b, h'.conf, (fun {p} hp => h'.zero_plain _ hp),
    fun p hp => ⟨(e p hp).1, (e p hp).2.1⟩⟩

omit [FiniteDimensional ℝ E] in
/-- To exhibit a limiting frame, one can transform to any smooth bundle locally. -/
theorem frame_of_iso {x : X} {u : Set X} {B C : Bundle X SpinGaugeGroup}
    {z w : Configuration X} {k : X → SpinGaugeGroup}
    (hu : IsOpen u) (hb : B.RegularOn ⊤ u)
    (hc : C.RegularAt ⊤ x) (hw : C.SmoothConfigAt ⊤ w x)
    (hr : B.rotationBundle = C.rotationBundle)
    (hk : ∀ᶠ a in 𝓝[u] x, B.SmoothBundleMapAt C ⊤ k a ∧ SpinGaugeGroup.rot (k a) = 1 ∧ B.act C k z a = w a) :
    LimitFrame B z u x :=
  iso_to_frame (fun _ hx => hb.regularAt (hu.mem_nhds hx)) hc hw hr hk

omit [FiniteDimensional ℝ E] in
/-- Gauges relating smoothly extending configurations themselves extend. -/
theorem extend_iso_cloud [Unparameterized X] {s : Set F} (hs : IsOpen s)
    (hf : ∀ x, (.limitPoint, x) ∈ s → BoundaryChartAt ⊤ x)
    {P : Bundle F SO4} {α : Connection F SO4} (ha : P.SmoothConnectionOn ⊤ α s)
    {B C : Bundle F SpinGaugeGroup} (hb : B.RegularOn ⊤ s) (hc : C.RegularOn ⊤ s)
    (br : B.rotationBundle = P) (cr : C.rotationBundle = P)
    {z w : Configuration F} (hz : B.SmoothConfigOn ⊤ z s) (hw : C.SmoothConfigOn ⊤ w s)
    {k : F → SpinGaugeGroup} (hk : B.SmoothBundleMapOn C ⊤ k (regularSlices s))
    (kr : ∀ p ∈ regularSlices s, SpinGaugeGroup.rot (k p) = 1)
    (kz : Set.EqOn (B.act C k z) w (regularSlices s)) :
    ∃ k' : F → SpinGaugeGroup, B.SmoothBundleMapOn C ⊤ k' s ∧ (∀ p ∈ s, SpinGaugeGroup.rot (k' p) = 1) ∧
      Set.EqOn (B.act C k' z) w s ∧
      ∀ p : F, (p.1 ≠ .limitPoint ∨ p ∉ s) → k' p = k p := by
  subst P
  obtain ⟨g, hg, gr, gz, e⟩ := extend_iso hs (regularSlices_open hs) (subset_closure_regularSlices hs)
    (fillable_cloud hs hf)
    (fun _ hx => hb.regularAt (hs.mem_nhds hx))
    (fun _ hx => hc.regularAt (hs.mem_nhds hx)) cr.symm
    (fun _ hx => (Bundle.smoothConnectionWithin_of_mem_nhds (hs.mem_nhds hx)).mp (ha _ hx))
    (fun _ hx => hz.smoothConfigAt (hs.mem_nhds hx))
    (fun _ hx => hw.smoothConfigAt (hs.mem_nhds hx))
    (fun _ hx => hk.smoothBundleMapAt ((regularSlices_open hs).mem_nhds hx))
    kr kz
  refine ⟨g, fun p hp => (hg p hp).smoothBundleMapWithin, gr, gz, ?_⟩
  rintro p (hp|hp)
  · exact e p (fun h => h.2 ⟨h.1, hp⟩)
  · exact e p (fun h => hp h.1)

/-! ## Packing and editing slices -/

private theorem solves_regularSlices {s : Set F} (hs : IsOpen s)
    {q : AugmentedEquation F W} {B : Bundle F SpinGaugeGroup} {z : Configuration F} {y : F → W}
    (hq : q.RegularBackgroundOn B.rotationBundle ρ s)
    (h : ∀ i : I, (q.slice (FilterLimit.at i)).Solves (B.pull (Prod.mk (.at i))) ρ
      (z ∘ Prod.mk (.at i)) (y ∘ Prod.mk (.at i)) (Prod.mk (.at i) ⁻¹' s)) :
    q.Solves B ρ z y (regularSlices s) := by
  have hreg : ∀ p ∈ regularSlices s, B.RegularAt ⊤ p ∧ B.SmoothConfigAt ⊤ z p ∧ (B.push ρ).SmoothSectionAt ⊤ y p := by
    rintro ⟨_ | ⟨i⟩, x⟩ hp
    · exact (hp.2 rfl).elim
    have hn : Prod.mk (.at i) ⁻¹' s ∈ 𝓝 x :=
      (continuous_const.prodMk continuous_id).continuousAt (hs.mem_nhds hp.1)
    exact ⟨goodAt_cloud (((h i).b x hp.1).regularAt hn),
      xa_cloud (((h i).conf x hp.1).smoothConfigAt hn),
      va_cloud (((h i).aux x hp.1).smoothSectionAt hn)⟩
  have hl := regularSlices_open hs
  have hb : B.RegularOn ⊤ (regularSlices s) := fun p hp => (hreg p hp).1.regularWithin
  have hz : B.SmoothConfigOn ⊤ z (regularSlices s) := fun p hp => (Bundle.smoothConfigWithin_iff_smoothConfigAt (hl.mem_nhds hp)).mpr (hreg p hp).2.1
  have hy : (B.push ρ).SmoothSectionOn ⊤ y (regularSlices s) := fun p hp => (hreg p hp).2.2.smoothSectionWithin
  refine ⟨hb, hz, hy, ?_⟩
  rintro ⟨_ | ⟨i⟩, x⟩ hp
  · exact (hp.2 rfl).elim
  exact (AugmentedEquation.res_slice hl hb (hq.mono hl regularSlices_subset) hz hy hp).symm.trans
    ((h i).zero x hp.1)

/-- Pack the individual bundles and fields, retaining the exact rotation
projection and solving on the open subset of the finite leaves. -/
theorem pack {s : Set F} (hs : IsOpen s)
    {P : Bundle F SO4} (_hP : P.RegularOn ⊤ s)
    {q : AugmentedEquation F W} (hq : q.RegularBackgroundOn P ρ s)
    {B : I → Bundle X SpinGaugeGroup} {z : I → Configuration X} {y : I → X → W}
    (hr : ∀ i, (B i).rotationBundle = P.pull (Prod.mk (.at i)))
    (h : ∀ i, (q.slice (FilterLimit.at i)).Solves (B i) ρ (z i) (y i) (Prod.mk (.at i) ⁻¹' s)) :
    ∃ (B' : Bundle F SpinGaugeGroup) (z' : Configuration F) (y' : F → W),
      B'.rotationBundle = P ∧ q.Solves B' ρ z' y' (regularSlices s) ∧
      ∀ i, B'.pull (Prod.mk (.at i)) = B i ∧ z' ∘ Prod.mk (.at i) = z i ∧
        y' ∘ Prod.mk (.at i) = y i := by
  obtain ⟨B', hr', eb⟩ := pack_bundle (ρ := SpinGaugeGroup.rot) (fun r => ⟨_, SpinGaugeGroup.rot_split r⟩) hr
  change B'.rotationBundle = P at hr'
  let z' : Configuration F := FilterLimit.extend₂ z 0
  let y' : F → W := FilterLimit.extend₂ y 0
  refine ⟨B', z', y', hr', solves_regularSlices hs (hr' ▸ hq) ?_, fun i => ⟨eb i, rfl, rfl⟩⟩
  intro i
  rw [eb]
  exact h i

omit [FiniteDimensional ℝ E] in
/-- Replace ∞ slice by new data, if it agrees on the solution domain. -/
theorem repack {s : Set F} (hs : IsOpen s)
    {P : Bundle F SO4} (hP : P.RegularOn ⊤ s)
    {q : AugmentedEquation F W} (hq : q.RegularBackgroundOn P ρ s)
    {B : Bundle F SpinGaugeGroup} {z : Configuration F} {y : F → W}
    (hr : B.rotationBundle = P) (h : q.Solves B ρ z y s)
    {B₀ : Bundle X SpinGaugeGroup} {z₀ : Configuration X} {y₀ : X → W}
    (hr₀ : B₀.rotationBundle = P.pull (Prod.mk .limitPoint))
    (h₀ : ∀ x, (.limitPoint, x) ∈ s →
      B₀.frame x = (B.pull (Prod.mk .limitPoint)).frame x ∧ z₀ x = z (.limitPoint, x) ∧ y₀ x = y (.limitPoint, x)) :
    ∃ (B' : Bundle F SpinGaugeGroup) (z' : Configuration F) (y' : F → W),
      B'.rotationBundle = P ∧ q.Solves B' ρ z' y' s ∧
      B'.pull (Prod.mk .limitPoint) = B₀ ∧ z' ∘ Prod.mk .limitPoint = z₀ ∧ y' ∘ Prod.mk .limitPoint = y₀ ∧
      ∀ p : F, p.1 ≠ .limitPoint → B'.frame p = B.frame p ∧ z' p = z p ∧ y' p = y p := by
  subst P
  obtain ⟨B', hr', eb, eB⟩ := replace_bundle (ρ := SpinGaugeGroup.rot) (B := B) hr₀
  obtain ⟨z', ez, eZ⟩ := replace_field z z₀ .limitPoint
  obtain ⟨y', ey, eY⟩ := replace_field y y₀ .limitPoint
  have fix : ∀ p : F, p.1 ≠ .limitPoint → B'.frame p = B.frame p ∧ z' p = z p ∧ y' p = y p :=
    fun p hp => ⟨eB p (fun e => (hp e).elim), eZ p (fun e => (hp e).elim),
      eY p (fun e => (hp e).elim)⟩
  refine ⟨B', z', y', hr', ?_, eb, ez, ey, fix⟩
  have e : ∀ p ∈ s, B'.frame p = B.frame p ∧ z' p = z p ∧ y' p = y p := by
    rintro ⟨t, x⟩ hx
    by_cases ht : t = .limitPoint
    · subst t
      obtain ⟨a, b, c⟩ := h₀ x hx
      exact ⟨eB _ fun _ => a, eZ _ fun _ => b, eY _ fun _ => c⟩
    · exact fix _ ht
  exact h.congr hs hq hr'
    (fun p hp _ _ => congrFun (e p hp).1 _)
    (fun p hp => (e p hp).2.1) (fun p hp => (e p hp).2.2)

end Yamabe.Uhlenbeck.Compactness

end
end OAI
