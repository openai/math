module

public import OAI.Yamabe.Manifolds.Space.Smoothness

namespace OAI

/-!
# Locality of smoothness
-/

public section

open Set Filter Topology

namespace Yamabe.Manifolds

open Space

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [Space X] [Space Y]
variable {n m : ℕ∞} {f f' : X → Y} {s t : Set X} {x : X}

/-! ## Restriction and locality for pointwise representatives -/

theorem Space.Fits.of_le (h : Fits n f s x) (hm : m ≤ n) : Fits m f s x :=
  ⟨h.continuous, h.parameter_map, fun k hk ↦ h.chart k (hk.trans hm)⟩

theorem Space.Fits.mono_of_mem_nhdsWithin (h : Fits n f s x)
    (hs : s ∈ 𝓝[t] x) : Fits n f t x := by
  refine ⟨h.continuous.mono_of_mem_nhdsWithin hs, ?_, ?_⟩
  · obtain ⟨p, hp, hp'⟩ := h.parameter_map
    exact ⟨p, hp, hp'.filter_mono (nhdsWithin_le_of_mem hs)⟩
  · intro k hk
    obtain ⟨g, hg, hg'⟩ := h.chart k hk
    exact ⟨g, hg, hg'.filter_mono (nhdsWithin_le_of_mem hs)⟩

theorem Space.Fits.mono (h : Fits n f s x) (ht : t ⊆ s) : Fits n f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

theorem Space.Fits.congr_of_eventuallyEq (h : Fits n f s x) (he : f' =ᶠ[𝓝[s] x] f)
    (hx : f' x = f x) : Fits n f' s x := by
  refine ⟨h.continuous.congr_of_eventuallyEq he hx, ?_, ?_⟩
  · obtain ⟨p, hp, hp'⟩ := h.parameter_map
    refine ⟨p, hp, ?_⟩
    filter_upwards [he, hp'] with z hz hpz using hpz.trans (congrArg _ hz.symm)
  · intro k hk
    obtain ⟨g, hg, hg'⟩ := h.chart k hk
    refine ⟨g, hg, ?_⟩
    filter_upwards [he, hg'] with z hz hgz
    rw [hx, hz, hgz]

theorem fits_iff_forall_nat :
    Fits n f s x ↔ ∀ k : ℕ, ↑k ≤ n → Fits k f s x := by
  refine ⟨fun h _ hk ↦ h.of_le hk, fun h ↦ ?_⟩
  have h0 := h 0 (by simp)
  exact ⟨h0.continuous, h0.parameter_map, fun k hk ↦ (h k hk).chart _ le_rfl⟩

theorem fits_top : Fits ⊤ f s x ↔ ∀ k : ℕ, Fits k f s x := by
  rw [fits_iff_forall_nat]
  simp

/-! ## Restriction and locality for smoothness -/

theorem smoothWithin_iff : SmoothWithin n f s x ↔ ∀ᶠ y in 𝓝[insert x s] x, Fits n f (insert x s) y :=
  ⟨SmoothWithin.test, SmoothWithin.mk⟩

theorem smoothWithin_iff_of_mem (hx : x ∈ s) :
    SmoothWithin n f s x ↔ ∀ᶠ y in 𝓝[s] x, Fits n f s y := by rw [smoothWithin_iff, insert_eq_of_mem hx]

theorem SmoothWithin.of_le (h : SmoothWithin n f s x) (hm : m ≤ n) : SmoothWithin m f s x :=
  ⟨h.test.mono fun _ hy ↦ hy.of_le hm⟩

@[simp] theorem smoothWithin_insert : SmoothWithin n f (insert x s) x ↔ SmoothWithin n f s x := by
  rw [smoothWithin_iff_of_mem (mem_insert ..), smoothWithin_iff]

theorem SmoothWithin.insert_self (h : SmoothWithin n f s x) : SmoothWithin n f (insert x s) x :=
  smoothWithin_insert.mpr h

theorem SmoothWithin.fits (h : SmoothWithin n f s x) : Fits n f s x :=
  (h.test.self_of_nhdsWithin (mem_insert ..)).mono (subset_insert ..)

theorem SmoothWithin.continuousWithinAt (h : SmoothWithin n f s x) : ContinuousWithinAt f s x :=
  h.fits.continuous

theorem SmoothWithin.mono_of_mem_nhdsWithin (h : SmoothWithin n f s x)
    (hs : s ∈ 𝓝[t] x) : SmoothWithin n f t x := by
  constructor
  have he := insert_mem_nhdsWithin_insert hs
  filter_upwards [h.test.filter_mono (nhdsWithin_le_of_mem he),
    eventually_eventually_nhdsWithin.mpr (eventually_mem_set.mpr he)]
    with _ hy hsy using hy.mono_of_mem_nhdsWithin hsy

theorem SmoothWithin.mono (h : SmoothWithin n f s x) (ht : t ⊆ s) : SmoothWithin n f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

theorem SmoothWithin.congr_set (h : SmoothWithin n f s x) (hst : s =ᶠ[𝓝 x] t) :
    SmoothWithin n f t x :=
  h.mono_of_mem_nhdsWithin (nhdsWithin_le_iff.mp (nhdsWithin_eq_iff_eventuallyEqSet.mpr hst).ge)

theorem SmoothWithin.congr_of_eventuallyEq_insert (h : SmoothWithin n f s x)
    (he : f' =ᶠ[𝓝[insert x s] x] f) : SmoothWithin n f' s x := by
  constructor
  filter_upwards [h.test, eventually_eventually_nhdsWithin.mpr he, he]
    with _ hy he' hy' using hy.congr_of_eventuallyEq he' hy'

theorem SmoothWithin.congr_of_eventuallyEq (h : SmoothWithin n f s x) (he : f' =ᶠ[𝓝[s] x] f)
    (hx : f' x = f x) : SmoothWithin n f' s x :=
  h.congr_of_eventuallyEq_insert (mem_nhdsWithin_insert.mpr ⟨hx, he⟩)

theorem SmoothWithin.congr_of_eventuallyEq_of_mem (h : SmoothWithin n f s x) (he : f' =ᶠ[𝓝[s] x] f)
    (hx : x ∈ s) : SmoothWithin n f' s x :=
  h.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

theorem SmoothWithin.congr (h : SmoothWithin n f s x) (he : ∀ y ∈ s, f' y = f y)
    (hx : f' x = f x) : SmoothWithin n f' s x :=
  h.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall he) hx

theorem SmoothWithin.congr_of_mem (h : SmoothWithin n f s x) (he : ∀ y ∈ s, f' y = f y)
    (hx : x ∈ s) : SmoothWithin n f' s x :=
  h.congr he (he _ hx)

theorem SmoothWithin.congr_of_insert (h : SmoothWithin n f s x) (he : ∀ y ∈ insert x s, f' y = f y) :
    SmoothWithin n f' s x :=
  h.congr_of_eventuallyEq_insert (eventually_nhdsWithin_of_forall he)

theorem SmoothWithin.eventually (h : SmoothWithin n f s x) :
    ∀ᶠ y in 𝓝[s] x, SmoothWithin n f s y := by
  refine Eventually.filter_mono (nhdsWithin_mono _ (subset_insert x s)) ?_
  filter_upwards [eventually_eventually_nhdsWithin.mpr h.test, eventually_mem_nhdsWithin]
    with _ hy hys using ((smoothWithin_iff_of_mem hys).mpr hy).mono (subset_insert ..)

/-! ## At, on, everywhere -/

@[simp] theorem smoothWithin_univ : SmoothWithin n f univ x ↔ SmoothAt n f x := Iff.rfl

theorem smoothAt_iff : SmoothAt n f x ↔ ∀ᶠ y in 𝓝 x, Fits n f univ y := by
  rw [SmoothAt, smoothWithin_iff_of_mem (mem_univ ..), nhdsWithin_univ]

theorem SmoothAt.fits (h : SmoothAt n f x) : Fits n f univ x := SmoothWithin.fits h

theorem SmoothAt.continuousAt (h : SmoothAt n f x) : ContinuousAt f x :=
  h.fits.continuous.continuousAt univ_mem

theorem SmoothAt.smoothWithin (h : SmoothAt n f x) : SmoothWithin n f s x :=
    SmoothWithin.mono h (subset_univ _)

theorem SmoothAt.eventually (h : SmoothAt n f x) : ∀ᶠ y in 𝓝 x, SmoothAt n f y := by
  simpa only [nhdsWithin_univ, smoothWithin_univ] using SmoothWithin.eventually h

theorem SmoothAt.of_le (h : SmoothAt n f x) (hm : m ≤ n) : SmoothAt m f x :=
  SmoothWithin.of_le h hm

theorem SmoothAt.congr_of_eventuallyEq (h : SmoothAt n f x) (he : f' =ᶠ[𝓝 x] f) : SmoothAt n f' x :=
  SmoothWithin.congr_of_eventuallyEq h (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds

theorem isOpen_smoothAt : IsOpen {x | SmoothAt n f x} :=
  isOpen_iff_mem_nhds.mpr fun _ hx ↦ SmoothAt.eventually hx

theorem SmoothWithin.smoothAt (h : SmoothWithin n f s x) (hs : s ∈ 𝓝 x) : SmoothAt n f x :=
  h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

theorem smoothWithin_iff_smoothAt (hs : s ∈ 𝓝 x) : SmoothWithin n f s x ↔ SmoothAt n f x :=
  ⟨(·.smoothAt hs), SmoothAt.smoothWithin⟩

theorem SmoothOn.smoothWithin (h : SmoothOn n f s) (hx : x ∈ s) : SmoothWithin n f s x := h x hx

theorem SmoothOn.fits (h : SmoothOn n f s) (hx : x ∈ s) : Fits n f s x := (h x hx).fits

theorem smoothOn_iff : SmoothOn n f s ↔ ∀ x ∈ s, Fits n f s x :=
  ⟨fun h _ hx ↦ h.fits hx, fun h _ hx ↦ (smoothWithin_iff_of_mem hx).mpr (eventually_nhdsWithin_of_forall h)⟩

theorem SmoothOn.continuousOn (h : SmoothOn n f s) : ContinuousOn f s :=
  fun x hx ↦ (h x hx).continuousWithinAt

theorem SmoothOn.of_le (h : SmoothOn n f s) (hm : m ≤ n) : SmoothOn m f s :=
  fun x hx ↦ (h x hx).of_le hm

theorem smoothOn_iff_forall_nat : SmoothOn n f s ↔ ∀ k : ℕ, ↑k ≤ n → SmoothOn k f s :=
  ⟨fun h _ hk ↦ h.of_le hk, fun h ↦ smoothOn_iff.mpr fun _ hx ↦
    fits_iff_forall_nat.mpr fun k hk ↦ (h k hk).fits hx⟩

theorem smoothOn_top : SmoothOn ⊤ f s ↔ ∀ k : ℕ, SmoothOn k f s := by
  rw [smoothOn_iff_forall_nat]
  simp

theorem SmoothOn.mono (h : SmoothOn n f s) (ht : t ⊆ s) : SmoothOn n f t :=
  fun x hx ↦ (h x (ht hx)).mono ht

theorem SmoothOn.congr (h : SmoothOn n f s) (he : ∀ x ∈ s, f' x = f x) : SmoothOn n f' s :=
  fun x hx ↦ (h x hx).congr_of_mem he hx

theorem SmoothOn.smoothAt (h : SmoothOn n f s) (hs : s ∈ 𝓝 x) : SmoothAt n f x :=
  (h x (mem_of_mem_nhds hs)).smoothAt hs

theorem smoothOn_iff_smoothAt (hs : IsOpen s) : SmoothOn n f s ↔ ∀ x ∈ s, SmoothAt n f x :=
  ⟨fun h _ hx ↦ h.smoothAt (hs.mem_nhds hx), fun h x hx ↦ (h x hx).smoothWithin⟩

theorem SmoothWithin.exists_smoothOn (h : SmoothWithin n f s x) :
    ∃ u ∈ 𝓝[insert x s] x, SmoothOn n f u := by
  let u := {y ∈ insert x s | Fits n f (insert x s) y}
  exact ⟨u, inter_mem self_mem_nhdsWithin h.test, smoothOn_iff.mpr fun _ hy ↦ hy.2.mono fun _ hz ↦ hz.1⟩

theorem smoothWithin_iff_exists_smoothOn :
    SmoothWithin n f s x ↔ ∃ u ∈ 𝓝[insert x s] x, SmoothOn n f u := by
  refine ⟨SmoothWithin.exists_smoothOn, ?_⟩
  rintro ⟨u, hu, h⟩
  obtain ⟨hx, hus⟩ := mem_nhdsWithin_insert.mp hu
  exact (h x hx).mono_of_mem_nhdsWithin hus

theorem smoothAt_iff_exists_smoothOn : SmoothAt n f x ↔ ∃ u ∈ 𝓝 x, SmoothOn n f u := by
  rw [SmoothAt, smoothWithin_iff_exists_smoothOn, insert_eq_of_mem (mem_univ _), nhdsWithin_univ]

theorem SmoothAt.exists_smoothOn (h : SmoothAt n f x) : ∃ u ∈ 𝓝 x, SmoothOn n f u :=
    smoothAt_iff_exists_smoothOn.mp h

theorem Smooth.smoothAt (h : Smooth n f) : SmoothAt n f x := h _

theorem Smooth.smoothWithin (h : Smooth n f) : SmoothWithin n f s x := (h _).smoothWithin

theorem Smooth.smoothOn (h : Smooth n f) : SmoothOn n f s := fun _ _ ↦ h.smoothWithin

@[simp] theorem smoothOn_univ : SmoothOn n f univ ↔ Smooth n f :=
  ⟨fun h x ↦ h x (mem_univ x), Smooth.smoothOn⟩

theorem Smooth.of_le (h : Smooth n f) (hm : m ≤ n) : Smooth m f := fun x ↦ (h x).of_le hm

theorem smooth_iff_forall_nat : Smooth n f ↔ ∀ k : ℕ, ↑k ≤ n → Smooth k f := by
  simpa only [smoothOn_univ] using smoothOn_iff_forall_nat (f := f) (s := univ) (n := n)

theorem smooth_top : Smooth ⊤ f ↔ ∀ k : ℕ, Smooth k f := by
  rw [smooth_iff_forall_nat]
  simp

theorem Smooth.fits (h : Smooth n f) : Fits n f univ x := (h x).fits

theorem smooth_iff_fits : Smooth n f ↔ ∀ x, Fits n f univ x := by
  rw [← smoothOn_univ, smoothOn_iff]
  simp

theorem Smooth.continuous (h : Smooth n f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (h x).continuousAt

end Yamabe.Manifolds

end

end OAI
