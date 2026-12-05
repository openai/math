module

public import OAI.Yamabe.Manifolds.Bundle.Connection
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.VectorSections

namespace OAI

/-!
# Extending bundles and fields from a dense set

We have a bundle over an old set u, extending in local frames:
on overlaps the transitions extend (`Engine`), or there is a
connection whose local representatives extend (`GlueConn`).
This latter version requires that relative gauges extend away from
isolated points; this is the hypothesis `CanGlue`.
-/

noncomputable section

namespace Yamabe.Uhlenbeck.Compactness.Extension
open Manifolds Filter Topology Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-! ## Extending the bundle -/

section Engine

variable {X G H : Type} [TopologicalSpace X] [Space X]
  [Group G] [TopologicalSpace G] [Space G]
  [Group H] [TopologicalSpace H] [Space H]

/-- Frames at the new points. Near x (in `d x`), `k x` are coordinates on
the old bundle over u, projecting to the given coordinates for an already
regular H-bundle. `d` and `k` outside s are arbitrary. -/
structure Atlas (ρ : G →G H) (s u : Set X) (B : Bundle X G)
    (d : X → Set X) (k : X → X → G) : Prop where
  dense : s ⊆ closure u
  old : u ⊆ s
  mem {x} : x ∈ s → x ∈ d x
  op {x} : x ∈ s → IsOpen (d x)
  sub {x} : x ∈ s → d x ⊆ s
  norm {x} : x ∈ u → B.frame x x = 1
  old_sub {x} : x ∈ u → d x ⊆ u
  eq_inv_frame {x} : x ∈ u → k x = (B.frame x)⁻¹
  rot {x y} : x ∈ s → y ∈ d x → y ∈ u → ρ (k x y) = ((B.push ρ).frame x y)⁻¹
  rot_norm {x} : x ∈ s → (B.push ρ).frame x x = 1
  rot_fr {x y} : x ∈ s → y ∈ d x → (B.push ρ).SmoothFrameAt ⊤ ((B.push ρ).frame x) y
  ext_ratio {x y} : x ∈ s → y ∈ d x →
    ∃ g : X → G, SmoothAt ⊤ g y ∧ g =ᶠ[𝓝[u] y] (fun z => k y z * (k x z)⁻¹)

namespace Atlas

variable [IsTopologicalGroup G] [T2Space G] [T2Space H]
  {ρ : G →G H} {s u : Set X} {B : Bundle X G} {d : X → Set X} {k : X → X → G}
  (h : Atlas ρ s u B d k) {x y : X}
include h

open Classical in
/-- The new local frames, retaining all old values elsewhere. -/
def extension (B : Bundle X G) (d : X → Set X) (k : X → X → G) (s u : Set X) : Bundle X G :=
  ⟨fun x y => if x ∈ s ∧ y ∈ d x then
      limUnder (𝓝[u] y) (fun z => k y z * (k x z)⁻¹)
    else B.frame x y⟩

local notation "R" => extension B d k s u

omit [IsTopologicalGroup G] [T2Space G] [T2Space H] in
theorem neBot (hx : x ∈ s) : (𝓝[u] x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (h.dense hx)

omit [IsTopologicalGroup G] [T2Space G] [T2Space H] in
theorem tendsto (hx : x ∈ s) (hy : y ∈ d x) :
    Tendsto (fun z => k y z * (k x z)⁻¹) (𝓝[u] y) (𝓝 ((R).frame x y)) := by
  classical
  obtain ⟨g, hg, e⟩ := h.ext_ratio hx hy
  simp only [extension, ite_eq_left (And.intro hx hy)]
  exact tendsto_nhds_limUnder
    ⟨g y, (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' e⟩

omit [IsTopologicalGroup G] [T2Space H] in
theorem on_dense (hx : x ∈ s) (hy : y ∈ d x) (hyu : y ∈ u) :
    (R).frame x y = (k x y)⁻¹ := by
  have e := tendsto_nhds_unique
    ((h.tendsto hx hy).mono_left (pure_le_nhdsWithin hyu)) (tendsto_pure_nhds _ _)
  simpa [h.eq_inv_frame hyu, h.norm hyu] using e

omit [IsTopologicalGroup G] [T2Space H] in
theorem preserved (hx : x ∉ s \ u) : (R).frame x = B.frame x := by
  classical
  funext y
  by_cases hxy : x ∈ s ∧ y ∈ d x
  · have hxu : x ∈ u := Classical.byContradiction fun hxu => hx ⟨hxy.1, hxu⟩
    simp [h.on_dense hxy.1 hxy.2 (h.old_sub hxu hxy.2), h.eq_inv_frame hxu]
  · simp only [extension, ite_eq_right hxy]

omit [IsTopologicalGroup G] [T2Space H] in
theorem normal (hx : x ∈ s) : (R).frame x x = 1 := by
  have := h.neBot hx
  exact tendsto_nhds_unique (h.tendsto hx (h.mem hx)) (by simp)

omit [IsTopologicalGroup G] [T2Space G] in
/-- Projected frame ratios have known limits, enforcing strict projection. -/
theorem projection : (R).push ρ = B.push ρ := by
  classical
  ext x y
  by_cases hxy : x ∈ s ∧ y ∈ d x
  · have hy := h.sub hxy.1 hxy.2
    have := h.neBot hy
    apply tendsto_nhds_unique ((ρ.smooth.continuous.tendsto _).comp (h.tendsto hxy.1 hxy.2))
    have ht := SmoothWithin.continuousWithinAt (h.rot_fr hxy.1 hxy.2)
    rw [continuousWithinAt_univ] at ht
    unfold ContinuousAt at ht
    simp only [h.rot_norm hy, inv_one, one_mul] at ht
    apply (ht.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((h.op hxy.1).mem_nhds hxy.2),
      mem_nhdsWithin_of_mem_nhds ((h.op hy).mem_nhds (h.mem hy))] with z hu hxz hyz
    simp only [Function.comp_apply, map_mul, map_inv,
      h.rot hxy.1 hxz hu, h.rot hy hyz hu, inv_inv]
  · simp only [Bundle.frame_push, extension, ite_eq_right hxy]

omit [T2Space H] in
/-- Cancellation identities ensure extended frame ratios are smooth. -/
theorem smooth (hx : x ∈ s) (hy : y ∈ d x) : (R).SmoothFrameAt ⊤ ((R).frame x) y := by
  have hys := h.sub hx hy
  obtain ⟨g, hg, e⟩ := h.ext_ratio hx hy
  have ee : ∀ᶠ z in 𝓝 y, g =ᶠ[𝓝[u] z] (fun t => k y t * (k x t)⁻¹) := by
    simp_rw [EventuallyEq, eventually_nhdsWithin_iff] at e ⊢
    exact Eventually.eventually_nhds e
  change SmoothAt ⊤ (fun z => ((R).frame y z)⁻¹ * (R).frame x z) y
  apply hg.congr_of_eventuallyEq
  filter_upwards [(h.op hx).mem_nhds hy,
    (h.op hys).mem_nhds (h.mem hys), hg.eventually, ee] with z hxz hyz hg e
  have := h.neBot (h.sub hx hxz)
  exact tendsto_nhds_unique ((h.tendsto hys hyz).inv.mul (h.tendsto hx hxz))
    ((hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      simpa [mul_assoc] using e))

omit [T2Space H] in
theorem good (hx : x ∈ s) : (R).RegularAt ⊤ x := by
  refine ⟨h.normal hx, ?_⟩
  rw [nhdsWithin_univ, show insert x univ = univ by simp]
  filter_upwards [(h.op hx).mem_nhds (h.mem hx)] with y hy
  exact ⟨h.normal (h.sub hx hy), h.smooth hx hy⟩

end Atlas

/-- Extended bundle compatible with the given limiting frames. -/
public structure IsExtension (ρ : G →G H) (s u : Set X)
    (B C : Bundle X G) (k : X → X → G) : Prop where
  rot : C.push ρ = B.push ρ
  good {x} : x ∈ s → C.RegularAt ⊤ x
  preserved {x} : x ∉ s \ u → C.frame x = B.frame x
  frame {x} : x ∈ s → C.frame x =ᶠ[𝓝[u] x] (k x)⁻¹

/-- Extension of principal bundle data. -/
theorem extend_bundle_of_ratios [IsTopologicalGroup G] [T2Space G] [T2Space H]
    {ρ : G →G H} {s u : Set X} {B : Bundle X G} {k : X → X → G}
    (hs : IsOpen s) (hu : IsOpen u) (hd : s ⊆ closure u) (ho : u ⊆ s)
    (hb : ∀ x ∈ u, B.RegularAt ⊤ x)
    (hp : ∀ x ∈ s, (B.push ρ).RegularAt ⊤ x)
    (old : ∀ x ∈ u, k x = (B.frame x)⁻¹)
    (rot : ∀ x ∈ s, ∀ᶠ y in 𝓝[u] x, ρ (k x y) = ((B.push ρ).frame x y)⁻¹)
    (ext : ∀ x ∈ s, ∀ᶠ y in 𝓝 x,
      ∃ g, SmoothAt ⊤ g y ∧ g =ᶠ[𝓝[u] y] k y * (k x)⁻¹) :
    ∃ C, IsExtension ρ s u B C k := by
  let p (x y : X) :=
    y ∈ s ∧ (x ∈ u → y ∈ u) ∧
    (y ∈ u → ρ (k x y) = ((B.push ρ).frame x y)⁻¹) ∧
    (B.push ρ).SmoothFrameAt ⊤ ((B.push ρ).frame x) y ∧
    ∃ g, SmoothAt ⊤ g y ∧ g =ᶠ[𝓝[u] y] k y * (k x)⁻¹
  let d x := interior {y | p x y}
  have hd' {x y} (h : y ∈ d x) : p x y := show y ∈ {y | p x y} from interior_subset h
  have ha : Atlas ρ s u B d k := {
    dense := hd
    old := ho
    mem := by
      intro x hx
      apply mem_interior_iff_mem_nhds.mpr
      have near : ∀ᶠ y in 𝓝 x, x ∈ u → y ∈ u :=
        eventually_imp_distrib_left.mpr (fun hx => hu.mem_nhds hx)
      have fr := (hp x hx).2
      rw [nhdsWithin_univ, show insert x univ = univ by simp] at fr
      filter_upwards [hs.mem_nhds hx, near, eventually_nhdsWithin_iff.mp (rot x hx),
        fr, ext x hx] with y a b c d e using ⟨a, b, c, d.2, e⟩
    op := fun _ => isOpen_interior
    sub := fun _ _ hy => (hd' hy).1
    norm := fun hx => (hb _ hx).1
    old_sub := fun hx _ hy => (hd' hy).2.1 hx
    eq_inv_frame := old _
    rot := fun _ hy => (hd' hy).2.2.1
    rot_norm := fun hx => (hp _ hx).1
    rot_fr := fun _ hy => (hd' hy).2.2.2.1
    ext_ratio := fun _ hy => (hd' hy).2.2.2.2
  }
  refine ⟨_, ha.projection, fun hx => ha.good hx, fun hx => ha.preserved hx, ?_⟩
  intro x hx
  rw [EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [(ha.op hx).mem_nhds (ha.mem hx)] with y hy
  exact ha.on_dense hx hy

section Gauge

variable {P Q : Bundle X G} {s u : Set X} {x : X} {k g : X → G}

public theorem eq_gauge_dense [T2Space G]
    (hx : x ∈ closure u) (hk : P.SmoothBundleMapAt Q ⊤ k x) (hg : P.SmoothBundleMapAt Q ⊤ g x)
    (e : k =ᶠ[𝓝[u] x] g) :
    k x = g x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h := tendsto_nhds_unique
    ((SmoothAt.continuousAt hk).tendsto.mono_left (show 𝓝[u] x ≤ _ from nhdsWithin_le_nhds))
    (((SmoothAt.continuousAt hg).tendsto.mono_left nhdsWithin_le_nhds).congr' <| by
      filter_upwards [e] with y hy
      rw [hy])
  exact mul_left_cancel (mul_right_cancel h)

end Gauge

omit [Space X] in
/-- If local regularity gives uniqueness of extension, local
extensions suffice. Used for gauges, configurations and sections.
Application supplies density via `sep`. -/
public theorem extend_field {Y : Type} {s u : Set X} {k : X → Y}
    (S : (X → Y) → X → Prop) (hs : IsOpen s)
    (ev : ∀ ⦃x f⦄, x ∈ s → S f x → ∀ᶠ y in 𝓝 x, S f y)
    (congr : ∀ ⦃x f g⦄, x ∈ s → S f x → g =ᶠ[𝓝 x] f → S g x)
    (sep : ∀ ⦃x f g⦄, x ∈ s → S f x → S g x → f =ᶠ[𝓝[u] x] g → f x = g x)
    (h : ∀ x ∈ s, ∃ g, S g x ∧ g =ᶠ[𝓝[u] x] k) :
    ∃ k', (∀ x ∈ s, S k' x) ∧ ∀ x ∉ s \ u, k' x = k x := by
  classical
  choose g hg e using h
  let k' (x) := if hx : x ∈ s then g x hx x else k x
  refine ⟨k', fun x hx => ?_, fun x hx => ?_⟩
  · have ee : ∀ᶠ y in 𝓝 x, g x hx =ᶠ[𝓝[u] y] k := by
      simp_rw [EventuallyEq, eventually_nhdsWithin_iff]
      exact Eventually.eventually_nhds (eventually_nhdsWithin_iff.mp (e x hx))
    apply congr hx (hg x hx)
    filter_upwards [hs.mem_nhds hx, ev hx (hg x hx), ee] with y hy hy' e'
    have ey := sep hy (hg y hy) hy' ((e y hy).trans e'.symm)
    simp only [k', dite_eq_left hy, ey]
  · by_cases hxs : x ∈ s
    · rw [show k' x = g x hxs x from dite_eq_left hxs]
      have hxu : x ∈ u := Classical.byContradiction fun h => hx ⟨hxs, h⟩
      exact (e x hxs).self_of_nhdsWithin hxu
    · exact dite_eq_right hxs

end Engine

/-! ## Hypothesis on automatic extension of relative gauges -/

section Fillable

variable {X E : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  (G : Type) [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- Relative gauges of smooth connection germs extend smoothly. -/
@[expose] public def Fillable (u : Set X) (x : X) : Prop :=
  ∀ ⦃P Q : Bundle X G⦄ ⦃A B : Connection X G⦄ ⦃k : X → G⦄,
    P.RegularAt ⊤ x → Q.RegularAt ⊤ x →
    P.SmoothConnectionAt ⊤ A x → Q.SmoothConnectionAt ⊤ B x →
    (∀ᶠ y in 𝓝[u] x, P.SmoothBundleMapAt Q ⊤ k y ∧ P.gauge Q k A y = B y) →
    ∃ k', P.SmoothBundleMapAt Q ⊤ k' x ∧ k' =ᶠ[𝓝[u] x] k

/-- Around any missing point, `Fillable` off the point itself.
Includes isolated punctures automatically, and is enough for
glueing local extensions. -/
@[expose] public def CanGlue (s u : Set X) : Prop :=
  ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ≠ x → Fillable G u y

public theorem fillable_of_mem {u : Set X} {x : X} (hx : x ∈ u) : Fillable G u x := by
  intro _ _ _ _ k _ _ _ _ h
  exact ⟨k, (h.self_of_nhdsWithin hx).1, EventuallyEq.rfl⟩

public theorem canGlue_of_finite [T1Space X] {s D : Set X}
    (hs : IsOpen s) (hd : D.Finite) : CanGlue G s (s \ D) := by
  intro x hx
  have hn : (D \ {x})ᶜ ∈ 𝓝 x :=
    hd.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hs.mem_nhds hx, hn] with y hy e ne
  exact fillable_of_mem G ⟨hy, fun h => e ⟨h, ne⟩⟩

public theorem canGlue_of_fillable {s u : Set X}
    (hs : IsOpen s) (h : ∀ x ∈ s, Fillable G u x) : CanGlue G s u := by
  intro x hx
  filter_upwards [hs.mem_nhds hx] with y hy
  exact fun _ => h y hy

end Fillable

/-! ## Extension via a connection -/

section GlueConn

variable {X E : Type} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E] [RegularModel X ⊤]
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

/-- Composition with the frame a. -/
theorem through_frame {P : Bundle X G} {a b : X → G} {x : X}
    (hp : P.RegularAt ⊤ x) (ha : P.SmoothBundleMapAt 1 ⊤ a x) (hb : P.SmoothBundleMapAt 1 ⊤ b x)
    {A c : Connection X G} (h : P.gauge 1 a A x = c x) :
    (1 : Bundle X G).gauge 1 (b * a⁻¹) c x = P.gauge 1 b A x := by
  have hk : (1 : Bundle X G).SmoothBundleMapAt 1 ⊤ (b * a⁻¹) x := hb.mul ha.inv
  have e := Bundle.gaugeWithin_gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ
    (hp.of_le le_top) Bundle.regularWithin_one Bundle.regularWithin_one
    (ha.of_le le_top) (hk.of_le le_top) A
  rw [mul_assoc, inv_mul_cancel, mul_one] at e
  exact (Bundle.gaugeWithin_congr_right h.symm).trans e

public theorem extend_bundle_of_conn [T2Space G]
    {H : Type} [Group H] [TopologicalSpace H] [Space H] [T2Space H]
    {ρ : G →G H} {s u : Set X} {B : Bundle X G} {k : X → X → G}
    (hs : IsOpen s) (hu : IsOpen u) (hd : s ⊆ closure u) (ho : u ⊆ s)
    (can : CanGlue G s u)
    (hb : ∀ x ∈ u, B.RegularAt ⊤ x)
    (hp : ∀ x ∈ s, (B.push ρ).RegularAt ⊤ x)
    (old : ∀ x ∈ u, k x = (B.frame x)⁻¹)
    (rot : ∀ x ∈ s, ∀ᶠ y in 𝓝[u] x, ρ (k x y) = ((B.push ρ).frame x y)⁻¹)
    (A : Connection X G)
    (reg : ∀ x ∈ s, ∃ c, (1 : Bundle X G).SmoothConnectionAt ⊤ c x ∧
      ∀ᶠ z in 𝓝[u] x, B.SmoothBundleMapAt 1 ⊤ (k x) z ∧ B.gauge 1 (k x) A z = c z) :
    ∃ C, IsExtension ρ s u B C k := by
  apply extend_bundle_of_ratios hs hu hd ho hb hp old rot
  intro x hx
  obtain ⟨c, hc, ec⟩ := reg x hx
  have hc' : ∀ᶠ y in 𝓝 x, (1 : Bundle X G).SmoothConnectionAt ⊤ c y := by
    simpa only [nhdsWithin_univ, Bundle.SmoothConnectionAt] using Bundle.SmoothConnectionWithin.eventually hc uniqueDiffOnLeaves_univ Bundle.regularWithin_one
  rw [eventually_nhdsWithin_iff] at ec
  filter_upwards [hs.mem_nhds hx, hc', ec.eventually_nhds, can x hx] with y hy hc ec can
  by_cases e : y = x
  · subst y
    rw [mul_inv_cancel]
    exact ⟨1, smoothAt_const, EventuallyEq.rfl⟩
  obtain ⟨d, hd, ed⟩ := reg y hy
  have he : ∀ᶠ z in 𝓝[u] y,
      (1 : Bundle X G).SmoothBundleMapAt 1 ⊤ (k y * (k x)⁻¹) z ∧
      (1 : Bundle X G).gauge 1 (k y * (k x)⁻¹) c z = d z := by
    filter_upwards [eventually_nhdsWithin_iff.mpr ec, ed, eventually_mem_nhdsWithin]
      with z hz hz' hu
    exact ⟨hz'.1.mul hz.1.inv, (through_frame (hb z hu) hz.1 hz'.1 hz.2).trans hz'.2⟩
  obtain ⟨g, hg, e⟩ := can e Bundle.regularAt_one Bundle.regularAt_one hc hd he
  exact ⟨g, by simpa using hg, e⟩

end GlueConn

/-! ## Dense uniqueness and pasting of sections -/

public section Paste

variable {X : Type} [TopologicalSpace X] [Space X]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type} [Group G] [TopologicalSpace G] [Space G]
  {s u : Set X} {x : X}

theorem eq_va_dense {B : VectorBundle X V} {f g : X → V}
    (hx : x ∈ closure u) (hf : B.SmoothSectionAt ⊤ f x) (hg : B.SmoothSectionAt ⊤ g x)
    (e : f =ᶠ[𝓝[u] x] g) :
    f x = g x := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h := tendsto_nhds_unique
    ((SmoothAt.continuousAt hf).tendsto.mono_left (show 𝓝[u] x ≤ _ from nhdsWithin_le_nhds))
    (((SmoothAt.continuousAt hg).tendsto.mono_left nhdsWithin_le_nhds).congr' <| by
      filter_upwards [e] with y hy
      rw [hy])
  exact (B.frame x x).symm.injective h

theorem eq_ca_dense {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
    [LieGroup G] {P : Bundle X G} {A B : Connection X G}
    (hx : x ∈ closure u) (ha : P.SmoothConnectionAt ⊤ A x) (hb : P.SmoothConnectionAt ⊤ B x)
    (e : A =ᶠ[𝓝[u] x] B) :
    A x = B x := by
  exact Bundle.potentialWithin_inj.mp <| eq_va_dense hx ha hb (e.mono fun _ => Bundle.potentialWithin_congr_right)

/-- Extend sections by pasting extensions in frame coordinates. -/
theorem extend_va {B : VectorBundle X V} {v : X → V}
    (hs : IsOpen s) (hd : s ⊆ closure u)
    (hb : ∀ x ∈ s, B.RegularAt ⊤ x)
    (hv : ∀ x ∈ s, ∃ g, SmoothAt ⊤ g x ∧
      ∀ᶠ y in 𝓝[u] x, (B.frame x y).symm (v y) = g y) :
    ∃ v', (∀ x ∈ s, B.SmoothSectionAt ⊤ v' x) ∧ ∀ x ∉ s \ u, v' x = v x := by
  apply extend_field (B.SmoothSectionAt ⊤) hs
    (fun _ _ hx hf => hf.eventually (hb _ hx))
    (fun _ _ _ _ hf => hf.congr_of_eventuallyEq)
    (fun _ _ _ hx => eq_va_dense (hd hx))
  intro x hx
  obtain ⟨g, hg, e⟩ := hv x hx
  refine ⟨fun y => B.frame x y (g y), ?_, ?_⟩
  · change SmoothAt ⊤ (fun y => (B.frame x y).symm (B.frame x y (g y))) x
    simpa only [ContinuousLinearEquiv.symm_apply_apply]
  · filter_upwards [e] with y hy
    rw [← hy, ContinuousLinearEquiv.apply_symm_apply]

end Paste

end Yamabe.Uhlenbeck.Compactness.Extension

end

end OAI
