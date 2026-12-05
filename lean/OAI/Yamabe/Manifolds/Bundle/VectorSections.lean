module

public import OAI.Yamabe.Manifolds.Bundle.VectorBundle
public import OAI.Yamabe.Manifolds.BundleLinearEquiv
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

/-!
# Vector bundle sections

The predicate `P.SmoothSectionWithin n f s x` literally asks for `SmoothWithin` on the vector of section coefficients
in local frame `P.frame x`; see `SmoothSectionWithin.smoothWithin` and `smoothSectionWithin_iff`. One can also test in any other regular
frame: `SmoothSectionWithin.coord`, `SmoothFrameWithin.smoothSectionWithin_iff`. Most operations work without hypotheses about the bundle:
the `RegularWithin` property that the bundle is regular is used only to derive locality (`SmoothSectionWithin.eventually`).
Other basic lemmas follow naming as in Space and Bundle.
-/

public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X : Type*} [TopologicalSpace X] [Space X]
variable {Y : Type*} [TopologicalSpace Y] [Space Y]
variable {n : ℕ∞} {s : Set X} {x : X}

namespace Bundle

variable {P : VectorBundle X E} {f g : X → E} {t : Set X} {m : ℕ∞}

/-! ## Basics -/

theorem smoothSectionWithin_iff : P.SmoothSectionWithin n f s x ↔ SmoothWithin n
    (fun y => (P.frame x y).symm (f y)) s x := Iff.rfl

theorem SmoothSectionWithin.smoothWithin (hf : P.SmoothSectionWithin n f s x) : SmoothWithin n
    (fun y => (P.frame x y).symm (f y)) s x := hf

theorem SmoothSectionAt.smoothAt (hf : P.SmoothSectionAt n f x) : SmoothAt n
    (fun y => (P.frame x y).symm (f y)) x := hf

theorem smoothSectionWithin_of_coord (hg : SmoothWithin n g s x)
    (he : ∀ y, (P.frame x y).symm (f y) = g y) :
    P.SmoothSectionWithin n f s x :=
  smoothSectionWithin_iff.mpr (hg.congr (fun y _ => he y) (he x))

theorem SmoothSectionWithin.of_le (hf : P.SmoothSectionWithin n f s x) (hm : m ≤ n) :
    P.SmoothSectionWithin m f s x :=
  SmoothWithin.of_le hf hm

theorem SmoothSectionAt.of_le (hf : P.SmoothSectionAt n f x) (hm : m ≤ n) :
    P.SmoothSectionAt m f x := SmoothSectionWithin.of_le hf hm

theorem SmoothSectionOn.of_le (hf : P.SmoothSectionOn n f s) (hm : m ≤ n) : P.SmoothSectionOn m f s := fun x hx => SmoothSectionWithin.of_le (hf x hx) hm

theorem SmoothSection.of_le (hf : P.SmoothSection n f) (hm : m ≤ n) : P.SmoothSection m f := fun x => SmoothSectionWithin.of_le (hf x) hm

theorem SmoothSectionWithin.mono_of_mem_nhdsWithin (hf : P.SmoothSectionWithin n f s x)
    (hs : s ∈ 𝓝[t] x) : P.SmoothSectionWithin n f t x :=
  SmoothWithin.mono_of_mem_nhdsWithin hf hs

theorem SmoothSectionWithin.mono (hf : P.SmoothSectionWithin n f s x) (ht : t ⊆ s) :
    P.SmoothSectionWithin n f t x :=
  hf.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

theorem SmoothSectionWithin.congr_set (hf : P.SmoothSectionWithin n f s x) (hst : s =ᶠ[𝓝 x] t) :
    P.SmoothSectionWithin n f t x :=
  hf.mono_of_mem_nhdsWithin (nhdsWithin_le_iff.mp (nhdsWithin_eq_iff_eventuallyEqSet.mpr hst).ge)

theorem SmoothSectionOn.mono (hf : P.SmoothSectionOn n f s) (ht : t ⊆ s) : P.SmoothSectionOn n f t :=
  fun y hy => (hf y (ht hy)).mono ht

@[simp] theorem smoothSectionWithin_insert : P.SmoothSectionWithin n f (insert x s) x ↔ P.SmoothSectionWithin n f s x :=
  smoothWithin_insert

theorem SmoothSectionWithin.insert_self (hf : P.SmoothSectionWithin n f s x) :
    P.SmoothSectionWithin n f (insert x s) x := smoothSectionWithin_insert.mpr hf

theorem SmoothSectionWithin.congr_of_eventuallyEq_insert (hf : P.SmoothSectionWithin n f s x)
    (he : g =ᶠ[𝓝[insert x s] x] f) : P.SmoothSectionWithin n g s x :=
  SmoothWithin.congr_of_eventuallyEq_insert hf <| he.mono fun y h => congrArg ((P.frame x y).symm ·) h

theorem SmoothSectionWithin.congr_of_eventuallyEq (hf : P.SmoothSectionWithin n f s x)
    (he : g =ᶠ[𝓝[s] x] f) (hx : g x = f x) : P.SmoothSectionWithin n g s x :=
  hf.congr_of_eventuallyEq_insert (mem_nhdsWithin_insert.mpr ⟨hx, he⟩)

theorem SmoothSectionWithin.congr_of_eventuallyEq_of_mem (hf : P.SmoothSectionWithin n f s x)
    (he : g =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : P.SmoothSectionWithin n g s x :=
  hf.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hx)

theorem SmoothSectionWithin.congr (hf : P.SmoothSectionWithin n f s x)
    (he : ∀ y ∈ s, g y = f y) (hx : g x = f x) : P.SmoothSectionWithin n g s x :=
  hf.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall he) hx

theorem SmoothSectionWithin.congr_of_mem (hf : P.SmoothSectionWithin n f s x)
    (he : ∀ y ∈ s, g y = f y) (hx : x ∈ s) : P.SmoothSectionWithin n g s x :=
  hf.congr he (he x hx)

theorem SmoothSectionAt.congr_of_eventuallyEq (hf : P.SmoothSectionAt n f x)
    (he : g =ᶠ[𝓝 x] f) : P.SmoothSectionAt n g x :=
  SmoothSectionWithin.congr_of_eventuallyEq hf (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds

theorem SmoothSectionOn.congr (hf : P.SmoothSectionOn n f s) (he : ∀ y ∈ s, g y = f y) :
    P.SmoothSectionOn n g s :=
  fun y hy => (hf y hy).congr_of_mem he hy

@[simp] theorem smoothSectionWithin_univ : P.SmoothSectionWithin n f univ x ↔ P.SmoothSectionAt n f x := Iff.rfl

theorem SmoothSectionAt.smoothSectionWithin (hf : P.SmoothSectionAt n f x) :
    P.SmoothSectionWithin n f s x := SmoothSectionWithin.mono hf (subset_univ _)

theorem SmoothSectionOn.smoothSectionWithin (hf : P.SmoothSectionOn n f s) (hx : x ∈ s) :
    P.SmoothSectionWithin n f s x := hf x hx

theorem SmoothSectionWithin.smoothSectionAt (hf : P.SmoothSectionWithin n f s x)
    (hs : s ∈ 𝓝 x) : P.SmoothSectionAt n f x :=
  hf.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs)

theorem SmoothSectionOn.smoothSectionAt (hf : P.SmoothSectionOn n f s) (hs : s ∈ 𝓝 x) :
    P.SmoothSectionAt n f x :=
  (hf x (mem_of_mem_nhds hs)).smoothSectionAt hs

theorem SmoothSection.smoothSectionAt (hf : P.SmoothSection n f) : P.SmoothSectionAt n f x := hf x

theorem SmoothSection.smoothSectionWithin (hf : P.SmoothSection n f) :
    P.SmoothSectionWithin n f s x := (hf x).smoothSectionWithin

theorem SmoothSection.smoothSectionOn (hf : P.SmoothSection n f) : P.SmoothSectionOn n f s := fun _ _ => hf.smoothSectionWithin

@[simp] theorem smoothSectionOn_univ : P.SmoothSectionOn n f univ ↔ P.SmoothSection n f :=
  ⟨fun hf x => hf x (mem_univ x), SmoothSection.smoothSectionOn⟩

theorem smoothSectionWithin_iff_smoothSectionAt (hs : s ∈ 𝓝 x) :
    P.SmoothSectionWithin n f s x ↔ P.SmoothSectionAt n f x :=
  ⟨(·.smoothSectionAt hs), SmoothSectionAt.smoothSectionWithin⟩

theorem smoothSectionOn_iff_smoothSectionAt (hs : IsOpen s) :
    P.SmoothSectionOn n f s ↔ ∀ y ∈ s, P.SmoothSectionAt n f y :=
  ⟨fun hf _ hy => hf.smoothSectionAt (hs.mem_nhds hy), fun hf y hy => (hf y hy).smoothSectionWithin⟩

section Pull

variable {r : Set Y} {y : Y} {p : Y → X}

theorem SmoothSectionWithin.pull' (hf : P.SmoothSectionWithin n f s (p y))
    (hp : SmoothWithin n p r y) (hm : ∀ᶠ z in 𝓝[r] y, p z ∈ s) :
    (P.pull p).SmoothSectionWithin n (f ∘ p) r y :=
  hf.smoothWithin.comp' hp hm

theorem SmoothSectionWithin.pull (hf : P.SmoothSectionWithin n f s (p y))
    (hp : SmoothWithin n p r y) (hm : MapsTo p r s) :
    (P.pull p).SmoothSectionWithin n (f ∘ p) r y :=
  hf.pull' hp (eventually_nhdsWithin_of_forall (fun _ h => hm h))

theorem SmoothSectionAt.pull_smoothWithin (hf : P.SmoothSectionAt n f (p y))
    (hp : SmoothWithin n p r y) : (P.pull p).SmoothSectionWithin n (f ∘ p) r y :=
  SmoothSectionWithin.pull hf hp (mapsTo_univ _ _)

theorem SmoothSectionAt.pull (hf : P.SmoothSectionAt n f (p y)) (hp : SmoothAt n p y) :
    (P.pull p).SmoothSectionAt n (f ∘ p) y :=
  hf.pull_smoothWithin hp

theorem SmoothSectionOn.pull (hf : P.SmoothSectionOn n f s) (hp : SmoothOn n p r)
    (hm : MapsTo p r s) :
    (P.pull p).SmoothSectionOn n (f ∘ p) r :=
  fun y hy => (hf _ (hm hy)).pull (hp y hy) hm

theorem SmoothSection.pull (hf : P.SmoothSection n f) (hp : Smooth n p) :
    (P.pull p).SmoothSection n (f ∘ p) :=
  fun y => (hf _).pull (hp y)

end Pull

/-! ## The trivial bundle -/

@[simp] theorem smoothSectionWithin_one : (1 : VectorBundle X E).SmoothSectionWithin n f s x ↔ SmoothWithin n f s x := Iff.rfl

@[simp] theorem smoothSectionAt_one : (1 : VectorBundle X E).SmoothSectionAt n f x ↔ SmoothAt n f x := Iff.rfl

@[simp] theorem smoothSectionOn_one : (1 : VectorBundle X E).SmoothSectionOn n f s ↔ SmoothOn n f s := Iff.rfl

@[simp] theorem smoothSection_one : (1 : VectorBundle X E).SmoothSection n f ↔ Smooth n f := Iff.rfl

@[jet low] theorem smoothSectionWithin_one_of_smoothWithin (hf : SmoothWithin n f s x) : (1 : VectorBundle X E).SmoothSectionWithin n f s x := hf

/-! ## Changing frame -/

section Frames

variable {e : X → E ≃L[ℝ] E}

theorem SmoothFrameWithin.cle_apply (he : P.SmoothFrameWithin n e s x) (hf : SmoothWithin n f s x) :
    P.SmoothSectionWithin n (fun y => e y (f y)) s x :=
  SmoothWithin.cle_apply (e := fun y => (P.frame x y)⁻¹ * e y) (u := f) he hf

theorem SmoothFrameAt.cle_apply (he : P.SmoothFrameAt n e x) (hf : SmoothAt n f x) :
    P.SmoothSectionAt n (fun y => e y (f y)) x := SmoothFrameWithin.cle_apply he hf

theorem SmoothFrameOn.cle_apply (he : P.SmoothFrameOn n e s) (hf : SmoothOn n f s) :
    P.SmoothSectionOn n (fun y => e y (f y)) s := fun x hx => SmoothFrameWithin.cle_apply (he x hx) (hf x hx)

theorem SmoothFrame.cle_apply (he : P.SmoothFrame n e) (hf : Smooth n f) :
    P.SmoothSection n (fun y => e y (f y)) := fun x => SmoothFrameWithin.cle_apply (he x) (hf x)

theorem SmoothSectionWithin.coord (hf : P.SmoothSectionWithin n f s x)
    (he : P.SmoothFrameWithin n e s x) :
    SmoothWithin n (fun y => (e y).symm (f y)) s x := by
  have h : SmoothWithin n (fun y => (e y).symm ((P.frame x y) ((P.frame x y).symm (f y)))) s x :=
    (SmoothWithin.cle_symm he).cle_apply hf.smoothWithin
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

theorem SmoothSectionAt.coord (hf : P.SmoothSectionAt n f x) (he : P.SmoothFrameAt n e x) :
    SmoothAt n (fun y => (e y).symm (f y)) x := SmoothSectionWithin.coord hf he

theorem SmoothSectionOn.coord (hf : P.SmoothSectionOn n f s) (he : P.SmoothFrameOn n e s) :
    SmoothOn n (fun y => (e y).symm (f y)) s := fun x hx => SmoothSectionWithin.coord (hf x hx) (he x hx)

theorem SmoothSection.coord (hf : P.SmoothSection n f) (he : P.SmoothFrame n e) :
    Smooth n (fun y => (e y).symm (f y)) := fun x => SmoothSectionWithin.coord (hf x) (he x)

theorem SmoothFrameWithin.smoothSectionWithin_iff (he : P.SmoothFrameWithin n e s x) :
    P.SmoothSectionWithin n f s x ↔ SmoothWithin n (fun y => (e y).symm (f y)) s x := by
  refine ⟨fun h => h.coord he, fun h => ?_⟩
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using he.cle_apply h

theorem SmoothFrameAt.smoothSectionAt_iff (he : P.SmoothFrameAt n e x) :
    P.SmoothSectionAt n f x ↔ SmoothAt n (fun y => (e y).symm (f y)) x :=
  SmoothFrameWithin.smoothSectionWithin_iff he

theorem SmoothFrameOn.smoothSectionOn_iff (he : P.SmoothFrameOn n e s) :
    P.SmoothSectionOn n f s ↔ SmoothOn n (fun y => (e y).symm (f y)) s :=
  forall₂_congr fun x hx => (he x hx).smoothSectionWithin_iff

theorem SmoothFrame.smoothSection_iff (he : P.SmoothFrame n e) : P.SmoothSection n f ↔ Smooth n
    (fun y => (e y).symm (f y)) :=
  forall_congr' fun x => (he x).smoothSectionAt_iff

@[jet] theorem smoothSectionWithin_frame_apply (hf : SmoothWithin n f s x) : P.SmoothSectionWithin n (fun y => P.frame x y (f y)) s x :=
  smoothFrameWithin_frame.cle_apply hf

end Frames

/-! ## Locality -/

theorem SmoothSectionWithin.eventually_insert (hf : P.SmoothSectionWithin n f s x)
    (hP : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.SmoothSectionWithin n f (insert x s) y := by
  filter_upwards [hf.insert_self.smoothWithin.eventually, hP.eventually_frame_insert] with y hy he using
    he.smoothSectionWithin_iff.mpr hy

theorem SmoothSectionWithin.eventually (hf : P.SmoothSectionWithin n f s x)
    (hP : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, P.SmoothSectionWithin n f s y :=
  ((hf.eventually_insert hP).filter_mono (nhdsWithin_mono _ (subset_insert ..))).mono fun _ h =>
    h.mono (subset_insert ..)

theorem SmoothSectionAt.eventually (hf : P.SmoothSectionAt n f x) (hP : P.RegularAt n x) :
    ∀ᶠ y in 𝓝 x, P.SmoothSectionAt n f y := by
  simpa only [nhdsWithin_univ, smoothSectionWithin_univ] using SmoothSectionWithin.eventually hf hP

theorem isOpen_smoothSectionAt (hP : P.Regular n) : IsOpen {x | P.SmoothSectionAt n f x} :=
  isOpen_iff_mem_nhds.mpr fun x h => SmoothSectionAt.eventually h (hP x)

theorem SmoothSectionWithin.exists_smoothSectionOn (hf : P.SmoothSectionWithin n f s x)
    (hP : P.RegularWithin n s x) :
    ∃ t ∈ 𝓝[insert x s] x, P.SmoothSectionOn n f t := by
  refine ⟨{y ∈ insert x s | P.SmoothSectionWithin n f (insert x s) y},
    inter_mem self_mem_nhdsWithin (hf.eventually_insert hP), ?_⟩
  exact fun _ hy => hy.2.mono fun _ hz => hz.1

theorem SmoothSectionAt.exists_smoothSectionOn (hf : P.SmoothSectionAt n f x) (hP : P.RegularAt n x) :
    ∃ t ∈ 𝓝 x, P.SmoothSectionOn n f t := by
  simpa only [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] using SmoothSectionWithin.exists_smoothSectionOn hf hP

theorem smoothSectionOn_iff_forall_nat (hP : P.RegularOn n s) :
    P.SmoothSectionOn n f s ↔ ∀ k : ℕ, ↑k ≤ n → P.SmoothSectionOn k f s := by
  refine ⟨fun h _ hk => h.of_le hk, fun h x hx => ?_⟩
  rw [smoothSectionWithin_iff, smoothWithin_iff_of_mem hx]
  filter_upwards [eventually_mem_nhdsWithin, (hP x hx).eventually_frame] with y hy he
  exact fits_iff_forall_nat.mpr fun k hk => ((h k hk y hy).coord (he.of_le hk)).fits

theorem smoothSectionOn_top (hP : P.RegularOn ⊤ s) : P.SmoothSectionOn ⊤ f s ↔ ∀ k :
    ℕ, P.SmoothSectionOn k f s := by
  rw [smoothSectionOn_iff_forall_nat hP]
  simp

theorem smoothSection_iff_forall_nat (hP : P.Regular n) :
    P.SmoothSection n f ↔ ∀ k : ℕ, ↑k ≤ n → P.SmoothSection k f := by
  simpa only [smoothSectionOn_univ] using smoothSectionOn_iff_forall_nat (s := univ) (f := f) (fun x _ => hP x)

theorem smoothSection_top (hP : P.Regular ⊤) : P.SmoothSection ⊤ f ↔ ∀ k :
    ℕ, P.SmoothSection k f := by
  rw [smoothSection_iff_forall_nat hP]
  simp

/-! ## Module operations -/

@[jet] theorem smoothSectionWithin_zero : P.SmoothSectionWithin n (fun _ => 0) s x := by
  simp only [smoothSectionWithin_iff, map_zero]
  exact smoothWithin_const

theorem smoothSectionAt_zero : P.SmoothSectionAt n (fun _ => 0) x := smoothSectionWithin_zero

theorem smoothSectionOn_zero : P.SmoothSectionOn n (fun _ => 0) s := fun _ _ => smoothSectionWithin_zero

theorem smoothSection_zero : P.SmoothSection n (fun _ => 0) := fun _ => smoothSectionWithin_zero

@[jet] theorem SmoothSectionWithin.add (hf : P.SmoothSectionWithin n f s x) (hg : P.SmoothSectionWithin n g s x) :
    P.SmoothSectionWithin n (fun y => f y + g y) s x := by
  simp only [smoothSectionWithin_iff, map_add]
  exact hf.smoothWithin.add hg.smoothWithin

theorem SmoothSectionAt.add (hf : P.SmoothSectionAt n f x) (hg : P.SmoothSectionAt n g x) :
    P.SmoothSectionAt n (fun y => f y + g y) x := SmoothSectionWithin.add hf hg

theorem SmoothSectionOn.add (hf : P.SmoothSectionOn n f s) (hg : P.SmoothSectionOn n g s) :
    P.SmoothSectionOn n (fun y => f y + g y) s := fun x hx => SmoothSectionWithin.add (hf x hx) (hg x hx)

theorem SmoothSection.add (hf : P.SmoothSection n f) (hg : P.SmoothSection n g) :
    P.SmoothSection n (fun y => f y + g y) := fun x => SmoothSectionWithin.add (hf x) (hg x)

@[jet] theorem SmoothSectionWithin.neg (hf : P.SmoothSectionWithin n f s x) : P.SmoothSectionWithin n (fun y => -f y) s x := by
  simp only [smoothSectionWithin_iff, map_neg]
  exact hf.smoothWithin.neg

theorem SmoothSectionAt.neg (hf : P.SmoothSectionAt n f x) : P.SmoothSectionAt n
    (fun y => -f y) x := SmoothSectionWithin.neg hf

theorem SmoothSectionOn.neg (hf : P.SmoothSectionOn n f s) : P.SmoothSectionOn n (fun y => -f y) s := fun x hx => SmoothSectionWithin.neg (hf x hx)

theorem SmoothSection.neg (hf : P.SmoothSection n f) : P.SmoothSection n (fun y => -f y) := fun x => SmoothSectionWithin.neg (hf x)

@[jet] theorem SmoothSectionWithin.sub (hf : P.SmoothSectionWithin n f s x) (hg : P.SmoothSectionWithin n g s x) :
    P.SmoothSectionWithin n (fun y => f y - g y) s x := by
  simp only [smoothSectionWithin_iff, map_sub]
  exact hf.smoothWithin.sub hg.smoothWithin

theorem SmoothSectionAt.sub (hf : P.SmoothSectionAt n f x) (hg : P.SmoothSectionAt n g x) :
    P.SmoothSectionAt n (fun y => f y - g y) x := SmoothSectionWithin.sub hf hg

theorem SmoothSectionOn.sub (hf : P.SmoothSectionOn n f s) (hg : P.SmoothSectionOn n g s) :
    P.SmoothSectionOn n (fun y => f y - g y) s := fun x hx => SmoothSectionWithin.sub (hf x hx) (hg x hx)

theorem SmoothSection.sub (hf : P.SmoothSection n f) (hg : P.SmoothSection n g) :
    P.SmoothSection n (fun y => f y - g y) := fun x => SmoothSectionWithin.sub (hf x) (hg x)

@[jet] theorem SmoothSectionWithin.smul {a : X → ℝ} (ha : SmoothWithin n a s x) (hf : P.SmoothSectionWithin n f s x) :
    P.SmoothSectionWithin n (fun y => a y • f y) s x := by
  simp only [smoothSectionWithin_iff, map_smul]
  exact ha.smul hf.smoothWithin

theorem SmoothSectionAt.smul {a : X → ℝ} (ha : SmoothAt n a x) (hf : P.SmoothSectionAt n f x) :
    P.SmoothSectionAt n (fun y => a y • f y) x := SmoothSectionWithin.smul ha hf

theorem SmoothSectionOn.smul {a : X → ℝ} (ha : SmoothOn n a s) (hf : P.SmoothSectionOn n f s) :
    P.SmoothSectionOn n (fun y => a y • f y) s := fun x hx => SmoothSectionWithin.smul (ha x hx) (hf x hx)

theorem SmoothSection.smul {a : X → ℝ} (ha : Smooth n a) (hf : P.SmoothSection n f) :
    P.SmoothSection n (fun y => a y • f y) := fun x => SmoothSectionWithin.smul (ha x) (hf x)

theorem SmoothSectionWithin.const_smul (hf : P.SmoothSectionWithin n f s x) (a : ℝ) :
    P.SmoothSectionWithin n (fun y => a • f y) s x :=
  hf.smul smoothWithin_const

theorem SmoothSectionAt.const_smul (hf : P.SmoothSectionAt n f x) (a : ℝ) : P.SmoothSectionAt n
    (fun y => a • f y) x := SmoothSectionWithin.const_smul hf a

theorem SmoothSectionOn.const_smul (hf : P.SmoothSectionOn n f s) (a : ℝ) : P.SmoothSectionOn n
    (fun y => a • f y) s :=
  fun x hx => SmoothSectionWithin.const_smul (hf x hx) a

theorem SmoothSection.const_smul (hf : P.SmoothSection n f) (a : ℝ) : P.SmoothSection n
    (fun y => a • f y) :=
  fun x => SmoothSectionWithin.const_smul (hf x) a

section Sums

variable {ι : Type*} {u : ι → X → E} {I : Finset ι}

@[jet] theorem smoothSectionWithin_sum (hu : ∀ i ∈ I, P.SmoothSectionWithin n (u i) s x) :
    P.SmoothSectionWithin n (fun y => ∑ i ∈ I, u i y) s x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact smoothSectionWithin_zero
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

theorem smoothSectionAt_sum (hu : ∀ i ∈ I, P.SmoothSectionAt n (u i) x) :
    P.SmoothSectionAt n (fun y => ∑ i ∈ I, u i y) x := smoothSectionWithin_sum hu

theorem smoothSectionOn_sum (hu : ∀ i ∈ I, P.SmoothSectionOn n (u i) s) :
    P.SmoothSectionOn n (fun y => ∑ i ∈ I, u i y) s := fun y hy => smoothSectionWithin_sum fun i hi => hu i hi y hy

theorem smoothSection_sum (hu : ∀ i ∈ I, P.SmoothSection n (u i)) :
    P.SmoothSection n (fun y => ∑ i ∈ I, u i y) := fun y => smoothSectionWithin_sum fun i hi => hu i hi y

theorem smoothSectionWithin_tsum (hu : ∀ i, P.SmoothSectionWithin n (u i) s x)
    (hf : LocallyFinite fun i => Function.support (u i)) :
    P.SmoothSectionWithin n (fun y => ∑' i, u i y) s x := by
  obtain ⟨I, t, ht, _, hs⟩ := hf.exists_finset_nhds_support_subset
    (fun _ => subset_univ _) (fun _ => isOpen_univ) x
  apply (smoothSectionWithin_sum (I := I) (fun i _ => hu i)).congr_of_eventuallyEq_insert
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with y hy
  exact tsum_eq_sum (fun i hi => not_ne_iff.mp fun h => hi (hs y hy h))

theorem smoothSectionWithin_finsum (hu : ∀ i, P.SmoothSectionWithin n (u i) s x)
    (hf : LocallyFinite fun i => Function.support (u i)) :
    P.SmoothSectionWithin n (fun y => ∑ᶠ i, u i y) s x := by
  obtain ⟨I, t, ht, _, hs⟩ := hf.exists_finset_nhds_support_subset
    (fun _ => subset_univ _) (fun _ => isOpen_univ) x
  apply (smoothSectionWithin_sum (I := I) (fun i _ => hu i)).congr_of_eventuallyEq_insert
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with y hy
  exact finsum_eq_sum_of_support_subset _ (hs y hy)

end Sums
end Bundle

/-! ## Convenience simp lemmas for evaluating frame expressions -/

section
variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

@[simp] theorem cle_one_apply (v : M) : (1 : M ≃L[R] M) v = v := rfl

@[simp] theorem cle_mul_apply (a b : M ≃L[R] M) (v : M) : (a * b) v = a (b v) := rfl

theorem cle_inv (a : M ≃L[R] M) : a⁻¹ = a.symm := rfl

@[simp] theorem cle_inv_apply (a : M ≃L[R] M) (v : M) : a⁻¹ v = a.symm v := rfl

@[simp] theorem cle_symm_one : (1 : M ≃L[R] M).symm = 1 := rfl

@[simp] theorem cle_symm_mul (a b : M ≃L[R] M) : (a * b).symm = b.symm * a.symm := rfl

@[simp] theorem cle_symm_inv (a : M ≃L[R] M) : (a⁻¹).symm = a := rfl

end
end Yamabe.Manifolds

end

end

end OAI
