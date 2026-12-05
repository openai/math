module
public import OAI.Yamabe.Manifolds.Bundle.ConfigFamilies
public import OAI.Yamabe.Manifolds.Bundle.InfiniteOrderConfigs
public import OAI.Yamabe.Manifolds.Bundle.SmoothConnections

namespace OAI

/-! # Families of configurations -/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Filter Topology
open Set

namespace Yamabe.Manifolds.Bundle
open Yamabe.Monopole

-- Avoid costly unfolding of the smoothness predicates at definitionally
-- equal bundles and fields.
attribute [local irreducible] SmoothSectionWithin ConnectionFamilyWithin

variable {X : Type} [TopologicalSpace X] [Space X]
  {E : Type} [Model X E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type} [TopologicalSpace T] [Space T]
  {P : Bundle X SpinGaugeGroup} {m n : ℕ∞} {A B : T → Configuration X}
  {s : Set X} {p : T} {x : X}

@[simp] theorem configFamilyWithin_univ : P.ConfigFamilyWithin n A univ p x ↔ P.ConfigFamilyAt n A p x := Iff.rfl

@[simp] theorem configFamilyOn_univ : P.ConfigFamilyOn n A univ ↔ P.ConfigFamily n A := by
  simp [ConfigFamilyOn, ConfigFamily]

theorem ConfigFamilyOn.configFamilyWithin (h : P.ConfigFamilyOn n A s) (hx : x ∈ s) :
    P.ConfigFamilyWithin n A s p x := h p x hx

theorem ConfigFamily.configFamilyAt (h : P.ConfigFamily n A) : P.ConfigFamilyAt n A p x := h p x

@[aos A]
theorem ConfigFamilyWithin.of_le (h : P.ConfigFamilyWithin n A s p x) (hm : m ≤ n) :
    P.ConfigFamilyWithin m A s p x :=
  ⟨h.A.of_le hm, h.v.of_le hm⟩

theorem ConfigFamilyOn.of_le (h : P.ConfigFamilyOn n A s) (hm : m ≤ n) : P.ConfigFamilyOn m A s :=
  fun p x hx => (h p x hx).of_le hm

theorem ConfigFamily.of_le (h : P.ConfigFamily n A) (hm : m ≤ n) : P.ConfigFamily m A :=
  fun p x => (h p x).of_le hm

@[aos A]
theorem ConfigFamilyWithin.smoothConfigWithin (h : P.ConfigFamilyWithin n A s p x) :
    P.SmoothConfigWithin n (A p) s x :=
  ⟨h.A.smoothConnectionWithin, h.v.pull (p := fun x => (p, x)) (y := x) (smoothWithin_const.prodMk smoothWithin_id) (fun ⦃_⦄ => id)⟩

theorem ConfigFamilyOn.smoothConfigOn (h : P.ConfigFamilyOn n A s) (p : T) : P.SmoothConfigOn n
    (A p) s :=
  fun x hx => (h p x hx).smoothConfigWithin

theorem ConfigFamily.smoothConfig (h : P.ConfigFamily n A) (p : T) : P.SmoothConfig n (A p) :=
  fun x => (h p x).smoothConfigAt

variable {a : Configuration X}

@[aos A]
theorem SmoothConfigWithin.configFamilyWithin (h : P.SmoothConfigWithin n a s x) :
    P.ConfigFamilyWithin n (fun _ => a) s p x :=
  ⟨h.A.connectionFamilyWithin, h.v.pull (p := Prod.snd) (y := (p, x)) smoothWithin_snd (fun ⦃_⦄ => id)⟩

theorem SmoothConfigOn.configFamilyOn (h : P.SmoothConfigOn n a s) : P.ConfigFamilyOn n
    (fun _ : T => a) s :=
  fun _ x hx => (h x hx).configFamilyWithin

theorem SmoothConfig.configFamily (h : P.SmoothConfig n a) : P.ConfigFamily n (fun _ : T => a) :=
  fun _ x => (h x).configFamilyAt

@[aos A]
theorem ConfigFamilyWithin.const (h : P.SmoothConfigWithin n a s x) : P.ConfigFamilyWithin n
    (fun _ => a) s p x :=
  h.configFamilyWithin

section
variable {D : Type} [TopologicalSpace D] [Space D] {f : D → T} {d : D}

@[aos A]
theorem ConfigFamilyWithin.comp (h : P.ConfigFamilyWithin n A s (f d) x) (hf : SmoothAt n f d) :
    P.ConfigFamilyWithin n (A ∘ f) s d x := by
  have hprod : SmoothWithin n (fun q : D × X => (f q.1, q.2)) (Prod.snd ⁻¹' s) (d, x) :=
    (hf.comp_smoothWithin smoothWithin_fst).prodMk smoothWithin_snd
  exact ⟨h.A.comp (f := f) hf,
    h.v.pull (p := fun q : D × X => (f q.1, q.2)) (y := (d, x)) hprod (fun ⦃_⦄ => id)⟩

theorem ConfigFamilyOn.comp (h : P.ConfigFamilyOn n A s) (hf : Smooth n f) :
    P.ConfigFamilyOn n (A ∘ f) s :=
  fun d x hx => (h _ x hx).comp (hf d)

theorem ConfigFamily.comp (h : P.ConfigFamily n A) (hf : Smooth n f) :
    P.ConfigFamily n (A ∘ f) :=
  fun d x => (h _ x).comp (hf d)

end

theorem ConfigFamilyWithin.congr_of_eventuallyEq (h : P.ConfigFamilyWithin n A s p x) (hx : x ∈ s)
    (h' : ∀ᶠ q : T × X in 𝓝[Prod.snd ⁻¹' s] (p, x), B q.1 q.2 = A q.1 q.2) :
    P.ConfigFamilyWithin n B s p x :=
  ⟨h.A.congr_of_eventuallyEq hx (h'.mono fun _ => congrArg Prod.fst),
    h.v.congr_of_eventuallyEq_of_mem (h'.mono fun _ => congrArg Prod.snd) hx⟩

theorem ConfigFamilyAt.congr_of_eventuallyEq (h : P.ConfigFamilyAt n A p x)
    (h' : ∀ᶠ q : T × X in 𝓝 (p, x), B q.1 q.2 = A q.1 q.2) :
    P.ConfigFamilyAt n B p x :=
  ConfigFamilyWithin.congr_of_eventuallyEq h (mem_univ x) (by simpa using h')

theorem ConfigFamilyOn.congr (h : P.ConfigFamilyOn n A s) (h' : ∀ p, EqOn (B p) (A p) s) :
    P.ConfigFamilyOn n B s :=
  fun p x hx => (h p x hx).congr_of_eventuallyEq hx
    (eventually_nhdsWithin_of_forall fun q hq => h' q.1 hq)

/-! ## Affine space -/

open Function (uncurry)

/-- Split a section of the pulled configuration difference bundle. -/
theorem smoothSectionWithin_configDifferences_pull_iff {f : T → X}
    {v : T → ConfigurationFiber X} {r : Set T} :
    (P.configDifferences.pull f).SmoothSectionWithin n v r p ↔
      (((tangentBundle X).hom P.gaugeAlgebraBundle).pull f).SmoothSectionWithin n (fun t => (v t).1) r p ∧
      (P.positiveSpinors.pull f).SmoothSectionWithin n (fun t => (v t).2) r p := by
  change ((((tangentBundle X).hom P.gaugeAlgebraBundle).pull f).sum (P.positiveSpinors.pull f)).SmoothSectionWithin n v r p ↔ _
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

theorem ConfigFamilyWithin.add (h : P.ConfigFamilyWithin n A s p x)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSectionWithin n (uncurry B) (Prod.snd ⁻¹' s) (p, x)) :
    P.ConfigFamilyWithin n (A + B) s p x := by
  obtain ⟨ha, hv⟩ := smoothSectionWithin_configDifferences_pull_iff.mp h'
  rw [gaugeAlgebraBundle_eq_ad] at ha
  exact ⟨h.A.add (B := fun t => (B t).A) ha, h.v.add hv⟩

theorem ConfigFamilyWithin.sub (h : P.ConfigFamilyWithin n A s p x)
    (h' : P.ConfigFamilyWithin n B s p x) :
    (P.configDifferences.pull Prod.snd).SmoothSectionWithin n (uncurry (A - B)) (Prod.snd ⁻¹' s) (p, x) := by
  rw [smoothSectionWithin_configDifferences_pull_iff, gaugeAlgebraBundle_eq_ad]
  exact ⟨h.A.sub h'.A, h.v.sub h'.v⟩

theorem ConfigFamilyWithin.of_sub (h : P.ConfigFamilyWithin n A s p x)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSectionWithin n (uncurry (B - A)) (Prod.snd ⁻¹' s) (p, x)) :
    P.ConfigFamilyWithin n B s p x := by
  simpa using h.add h'

theorem ConfigFamilyAt.add (h : P.ConfigFamilyAt n A p x)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSectionAt n (uncurry B) (p, x)) :
    P.ConfigFamilyAt n (A + B) p x :=
  ConfigFamilyWithin.add h h'

theorem ConfigFamilyAt.sub (h : P.ConfigFamilyAt n A p x) (h' : P.ConfigFamilyAt n B p x) :
    (P.configDifferences.pull Prod.snd).SmoothSectionAt n (uncurry (A - B)) (p, x) :=
  ConfigFamilyWithin.sub h h'

theorem ConfigFamilyAt.of_sub (h : P.ConfigFamilyAt n A p x)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSectionAt n (uncurry (B - A)) (p, x)) :
    P.ConfigFamilyAt n B p x := by
  simpa using h.add h'

theorem ConfigFamilyOn.add (h : P.ConfigFamilyOn n A s)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSectionOn n (uncurry B) (Prod.snd ⁻¹' s)) :
    P.ConfigFamilyOn n (A + B) s :=
  fun p x hx => (h p x hx).add (h' (p, x) hx)

theorem ConfigFamilyOn.sub (h : P.ConfigFamilyOn n A s) (h' : P.ConfigFamilyOn n B s) :
    (P.configDifferences.pull Prod.snd).SmoothSectionOn n (uncurry (A - B)) (Prod.snd ⁻¹' s) :=
  fun q hx => (h q.1 q.2 hx).sub (h' q.1 q.2 hx)

theorem ConfigFamilyOn.of_sub (h : P.ConfigFamilyOn n A s)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSectionOn n (uncurry (B - A)) (Prod.snd ⁻¹' s)) :
    P.ConfigFamilyOn n B s := by
  simpa using h.add h'

theorem ConfigFamily.add (h : P.ConfigFamily n A)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSection n (uncurry B)) :
    P.ConfigFamily n (A + B) :=
  fun p x => (h p x).add (h' (p, x))

theorem ConfigFamily.sub (h : P.ConfigFamily n A) (h' : P.ConfigFamily n B) :
    (P.configDifferences.pull Prod.snd).SmoothSection n (uncurry (A - B)) :=
  fun q => (h q.1 q.2).sub (h' q.1 q.2)

theorem ConfigFamily.of_sub (h : P.ConfigFamily n A)
    (h' : (P.configDifferences.pull Prod.snd).SmoothSection n (uncurry (B - A))) :
    P.ConfigFamily n B := by
  simpa using h.add h'

/-- The raw values of a configuration, though taken in the discontinuous global frame,
vary regularly in a family at any fixed spatial point. -/
theorem ConfigFamilyWithin.smoothAt (h : P.ConfigFamilyWithin n A s p x) (hx : x ∈ s) :
    SmoothAt n (fun t => A t x) p := by
  -- Subtract a constant family to obtain a vector bundle section.
  have hcoord : SmoothAt n (fun t => (P.configDifferences.frame x x).symm (A t x - A p x)) p :=
    ((h.sub h.smoothConfigWithin.configFamilyWithin).pull (p := fun t => (t, x)) (y := p)
      (smoothWithin_id.prodMk smoothWithin_const) (fun _ _ => hx)).smoothWithin
  have hframe : SmoothAt n (fun _ => P.configDifferences.frame x x) p := smoothAt_const
  have hadd : SmoothAt n (fun _ => A p x) p := smoothAt_const
  simpa only [ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel] using
    (hframe.cle_apply hcoord).add hadd

theorem ConfigFamilyAt.smoothAt (h : P.ConfigFamilyAt n A p x) :
    SmoothAt n (fun t => A t x) p :=
  ConfigFamilyWithin.smoothAt h (mem_univ x)

theorem ConfigFamilyOn.smooth (h : P.ConfigFamilyOn n A s) (hx : x ∈ s) :
    Smooth n (fun t => A t x) :=
  fun p => (h p x hx).smoothAt hx

theorem ConfigFamily.smooth (h : P.ConfigFamily n A) (x : X) :
    Smooth n (fun t => A t x) :=
  fun p => (h p x).smoothAt

/-! ## Trivial bundle -/

theorem configFamilyWithin_one_iff_smoothSectionWithin :
    (1 : Bundle X SpinGaugeGroup).ConfigFamilyWithin n A s p x ↔
      ((1 : Bundle X SpinGaugeGroup).configDifferences.pull Prod.snd).SmoothSectionWithin n (uncurry A) (Prod.snd ⁻¹' s) (p, x) := by
  have h : (1 : Bundle X SpinGaugeGroup).ConfigFamilyWithin n (0 : T → Configuration X) s p x :=
    smoothConfigWithin_one_zero.configFamilyWithin
  exact ⟨fun h' => by simpa using h'.sub h, fun h' => by simpa using h.add h'⟩

theorem configFamilyWithin_one_iff (ht : tangentBundle X = 1) :
    (1 : Bundle X SpinGaugeGroup).ConfigFamilyWithin n A s p x ↔ SmoothWithin n (uncurry A) (Prod.snd ⁻¹' s) (p, x) := by
  rw [configFamilyWithin_one_iff_smoothSectionWithin, configDifferences_one ht, pull_one, smoothSectionWithin_one]

theorem configFamilyAt_one_iff (ht : tangentBundle X = 1) :
    (1 : Bundle X SpinGaugeGroup).ConfigFamilyAt n A p x ↔ SmoothAt n (uncurry A) (p, x) :=
  configFamilyWithin_one_iff ht

theorem configFamilyOn_one_iff (ht : tangentBundle X = 1) :
    (1 : Bundle X SpinGaugeGroup).ConfigFamilyOn n A s ↔ SmoothOn n (uncurry A) (Prod.snd ⁻¹' s) :=
  ⟨fun h q hx => (configFamilyWithin_one_iff ht).mp (h q.1 q.2 hx),
   fun h p x hx => (configFamilyWithin_one_iff ht).mpr (h (p, x) hx)⟩

theorem configFamily_one_iff (ht : tangentBundle X = 1) :
    (1 : Bundle X SpinGaugeGroup).ConfigFamily n A ↔ Smooth n (uncurry A) := by
  rw [← configFamilyOn_univ, configFamilyOn_one_iff ht, preimage_univ, smoothOn_univ]

/-! ## Spatial restriction -/

section
variable [RegularModel X 1] {r : Set X}

theorem ConfigFamilyWithin.mono_of_mem_nhdsWithin (h : P.ConfigFamilyWithin n A s p x)
    (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : s ∈ 𝓝[r] x)
    (hP : P.RegularWithin 1 s x) :
    P.ConfigFamilyWithin n A r p x :=
  ⟨h.A.mono_of_mem_nhdsWithin hx hr hs hrs hP.adjointGaugeBundle,
   h.v.mono_of_mem_nhdsWithin (tendsto_snd_famW p hrs)⟩

theorem ConfigFamilyWithin.mono (h : P.ConfigFamilyWithin n A s p x)
    (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : r ⊆ s)
    (hP : P.RegularWithin 1 s x) :
    P.ConfigFamilyWithin n A r p x :=
  h.mono_of_mem_nhdsWithin hx hr hs (mem_of_superset self_mem_nhdsWithin hrs) hP

theorem ConfigFamilyOn.mono (h : P.ConfigFamilyOn n A s)
    (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s) (hrs : r ⊆ s) (hP : P.RegularOn 1 s) :
    P.ConfigFamilyOn n A r :=
  fun p x hx => (h p x (hrs hx)).mono hx hr hs hrs (hP x (hrs hx))

theorem ConfigFamilyAt.configFamilyWithin (h : P.ConfigFamilyAt n A p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularAt 1 x) :
    P.ConfigFamilyWithin n A s p x :=
  ConfigFamilyWithin.mono h hx hs uniqueDiffOnLeaves_univ (subset_univ _) hP

theorem ConfigFamily.configFamilyOn (h : P.ConfigFamily n A) (hs : UniqueDiffOnLeaves s)
    (hP : P.Regular 1) :
    P.ConfigFamilyOn n A s :=
  fun p x hx => (h p x).configFamilyWithin hx hs (hP x)

theorem configFamilyWithin_iff_configFamilyAt (hs : s ∈ 𝓝 x) :
    P.ConfigFamilyWithin n A s p x ↔ P.ConfigFamilyAt n A p x := by
  constructor
  · intro h
    apply (h.smoothConfigWithin.smoothConfigAt hs).configFamilyAt.of_sub
    exact (h.sub h.smoothConfigWithin.configFamilyWithin).smoothSectionAt (continuous_snd.continuousAt.preimage_mem_nhds hs)
  · intro h
    apply ((smoothConfigWithin_iff_smoothConfigAt hs).mpr h.smoothConfigAt).configFamilyWithin.of_sub
    exact (h.sub h.smoothConfigAt.configFamilyAt).smoothSectionWithin

theorem ConfigFamilyWithin.configFamilyAt (h : P.ConfigFamilyWithin n A s p x) (hs : s ∈ 𝓝 x) :
    P.ConfigFamilyAt n A p x :=
  (configFamilyWithin_iff_configFamilyAt hs).mp h

theorem ConfigFamilyOn.configFamilyAt (h : P.ConfigFamilyOn n A s) (hs : s ∈ 𝓝 x) :
    P.ConfigFamilyAt n A p x :=
  (h p x (mem_of_mem_nhds hs)).configFamilyAt hs

variable [RegularModel X (n+1)]

theorem ConfigFamilyWithin.eventually (h : P.ConfigFamilyWithin n A s p x) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin (n+1) s x) :
    ∀ᶠ q in 𝓝[Prod.snd ⁻¹' s] (p, x), P.ConfigFamilyWithin n A s q.1 q.2 := by
  have hcfg : (P.configDifferences.pull Prod.snd).RegularWithin n (Prod.snd ⁻¹' s) (p, x) :=
    (hP.of_le le_self_add).configDifferences.pull smoothWithin_snd (mapsTo_preimage _ _)
  have ht : Tendsto Prod.snd (𝓝[Prod.snd ⁻¹' s] (p, x)) (𝓝[s] x) :=
    continuous_snd.continuousAt.continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage _ _)
  filter_upwards [ht.eventually (h.smoothConfigWithin.eventually hs hP),
    (h.sub h.smoothConfigWithin.configFamilyWithin).eventually hcfg] with q hq hdiff
  exact hq.configFamilyWithin.of_sub hdiff

theorem ConfigFamilyAt.eventually (h : P.ConfigFamilyAt n A p x) (hP : P.RegularAt (n+1) x) :
    ∀ᶠ q in 𝓝 (p, x), P.ConfigFamilyAt n A q.1 q.2 := by
  simpa using ConfigFamilyWithin.eventually h uniqueDiffOnLeaves_univ hP

end

/-! ## Infinite regularity -/

section top
variable [RegularModel X ⊤]

theorem configFamilyWithin_top (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin ⊤ s x) :
    P.ConfigFamilyWithin ⊤ A s p x ↔
      ∀ᶠ q in 𝓝[Prod.snd ⁻¹' s] (p, x), ∀ k : ℕ, P.ConfigFamilyWithin k A s q.1 q.2 := by
  constructor
  · exact fun h => (h.eventually hs hP).mono fun _ hy _ => hy.of_le le_top
  intro h
  have ht : Tendsto (fun y => (p, y)) (𝓝[s] x) (𝓝[Prod.snd ⁻¹' s] (p, x)) :=
    (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun ⦃_⦄ => id)
  have hbase : P.ConfigFamilyWithin ⊤ (fun _ : T => A p) s p x :=
    ((smoothConfigWithin_top hx hs hP).mpr ((ht.eventually h).mono fun _ hq k => (hq k).smoothConfigWithin)).configFamilyWithin
  have hcfg : (P.configDifferences.pull Prod.snd).RegularWithin ⊤ (Prod.snd ⁻¹' s) (p, x) :=
    hP.configDifferences.pull smoothWithin_snd (mapsTo_preimage _ _)
  apply hbase.of_sub
  apply smoothSectionWithin_of_eventually_forall_nat (show (p, x) ∈ Prod.snd ⁻¹' s from hx) hcfg
  filter_upwards [h, hbase.eventually hs hP] with q hq hb
  exact fun k _ => (hq k).sub (hb.of_le le_top)

theorem configFamilyAt_top (hP : P.RegularAt ⊤ x) :
    P.ConfigFamilyAt ⊤ A p x ↔
      ∀ᶠ q in 𝓝 (p, x), ∀ k : ℕ, P.ConfigFamilyAt k A q.1 q.2 := by
  simpa using configFamilyWithin_top (A := A) (p := p) (mem_univ x) uniqueDiffOnLeaves_univ hP

theorem configFamilyOn_top (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn ⊤ s) :
    P.ConfigFamilyOn ⊤ A s ↔ ∀ k : ℕ, P.ConfigFamilyOn k A s :=
  ⟨fun h _ => h.of_le le_top,
   fun h _ x hx => (configFamilyWithin_top hx hs (hP x hx)).mpr
    (eventually_nhdsWithin_of_forall fun q hq k => h k q.1 q.2 hq)⟩

theorem configFamily_top (hP : P.Regular ⊤) :
    P.ConfigFamily ⊤ A ↔ ∀ k : ℕ, P.ConfigFamily k A := by
  simpa only [configFamilyOn_univ] using configFamilyOn_top (A := A) uniqueDiffOnLeaves_univ hP.regularOn

end top

/-! ## Joining connections in a family -/

variable [RegularModel X 1]

@[aos A]
theorem ConnectionFamilyWithin.joinConn {α : T → Connection X SO4}
    {a : T → Connection X AdjointGaugeGroup}
    (hα : P.rotationBundle.ConnectionFamilyWithin n α s p x) (ha : P.adjointGaugeBundle.ConnectionFamilyWithin n a s p x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) :
    P.ConnectionFamilyWithin n (fun t => joinConn (α t) (a t)) s p x := by
  refine ConnectionFamilyWithin.of_push₂ SpinGaugeGroup.rot SpinGaugeGroup.adj (ContinuousLinearMap.id ℝ _) ?_ ?_ ?_ hx hs hP
  · rw [SpinGaugeGroup.dLie_rot, SpinGaugeGroup.dLie_adj]; exact fun _ => rfl
  · simp only [push_rot_joinConn]
    exact hα
  · simp only [push_adj_joinConn]
    exact ha

theorem ConnectionFamilyOn.joinConn {α : T → Connection X SO4}
    {a : T → Connection X AdjointGaugeGroup}
    (hα : P.rotationBundle.ConnectionFamilyOn n α s) (ha : P.adjointGaugeBundle.ConnectionFamilyOn n a s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 1 s) :
    P.ConnectionFamilyOn n (fun t => joinConn (α t) (a t)) s :=
  fun p x hx => (hα p x hx).joinConn (ha p x hx) hx hs (hP x hx)

theorem ConnectionFamily.joinConn {α : T → Connection X SO4} {a : T → Connection X AdjointGaugeGroup}
    (hα : P.rotationBundle.ConnectionFamily n α) (ha : P.adjointGaugeBundle.ConnectionFamily n a)
    (hP : P.Regular 1) :
    P.ConnectionFamily n (fun t => joinConn (α t) (a t)) :=
  fun p x => (hα p x).joinConn (ha p x) (hP x)

end Yamabe.Manifolds.Bundle

end

end OAI
