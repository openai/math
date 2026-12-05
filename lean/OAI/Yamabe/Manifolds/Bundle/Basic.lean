module

public import OAI.Yamabe.Manifolds.Bundle.LocalFrames
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-!
# Basic principal bundle calculus

API convention: `mul` stays with the kind of the left factor (SmoothFrameWithin * SmoothWithin, SmoothBundleMapWithin * SmoothBundleMapWithin).
Use `act` for SmoothBundleMapWithin * SmoothFrameWithin. Use `.inv_mul`, `.mul_inv` to compare frames (output SmoothWithin and SmoothBundleMapWithin
respectively). For SmoothBundleMapWithin one can also use `.inv`. `coord` explicitly gives SmoothWithin in other
frames. The group operations don't need good bundles at all.
`eventually` of SmoothFrameWithin, SmoothBundleMapWithin needs good bundles.

Statements written in pointwise form (`fun x => f x * g x`) or `∘` for pullback.
-/

public section

open Filter Topology Set

namespace Yamabe.Manifolds.Bundle

variable {X Y Z G H K : Type*}

section Operations

variable (P : Bundle X G) (Q : Bundle X H) (ρ : G → H) (f : Y → X)

@[simp] theorem pull_one [One G] : pull (G := G) 1 f = 1 := rfl

@[simp] theorem pull_id : P.pull id = P := rfl

theorem pull_const [One G] {x : X} (h : P.frame x x = 1) : P.pull (fun _ : Y => x) = 1 := by
  ext; exact h

theorem pull_pull (g : Z → Y) : (P.pull f).pull g = P.pull (f ∘ g) := rfl

@[simp] theorem push_id : P.push id = P := rfl

theorem push_push (σ : H → K) : (P.push ρ).push σ = P.push (σ ∘ ρ) := rfl

theorem pull_push : (P.push ρ).pull f = (P.pull f).push ρ := rfl

theorem pull_prod : (P.prod Q).pull f = (P.pull f).prod (Q.pull f) := rfl

variable [Group G] [Group H] {F : Type*} [FunLike F G H] [MonoidHomClass F G H]

theorem push_one (σ : F) : (1 : Bundle X G).push σ = 1 := by ext; simp

theorem pull_rebase (g : X → G) :
    (P.rebase g).pull f = (P.pull f).rebase (g ∘ f) := rfl

theorem push_rebase (g : X → G) (σ : F) :
    (P.rebase g).push σ = (P.push σ).rebase (σ ∘ g) := by ext; simp

theorem rebase_rebase (g h : X → G) :
    (P.rebase g).rebase h = P.rebase (fun x => h x * g x) := by ext; simp [mul_assoc]

theorem rebase_one : P.rebase (fun _ => 1) = P := by ext; simp

end Operations

variable [TopologicalSpace X] [Space X] [TopologicalSpace Y] [Space Y]
  [Group G] [TopologicalSpace G] [Space G]
  [Group H] [TopologicalSpace H] [Space H]

variable {P Q R : Bundle X G} {f g : X → G} {m n : ℕ∞} {s t : Set X} {x : X}
  {P' Q' : Bundle X H} {f' : X → H} {a : Y → X} {u : Set Y} {y : Y}

/-! ## Local predicates -/

theorem SmoothFrameWithin.smoothWithin (h : P.SmoothFrameWithin n f s x) :
    SmoothWithin n (fun y => (P.frame x y)⁻¹ * f y) s x := h

theorem SmoothBundleMapWithin.smoothWithin (h : P.SmoothBundleMapWithin Q n f s x) :
    SmoothWithin n (fun y => (Q.frame x y)⁻¹ * f y * P.frame x y) s x := h

theorem SmoothFrameWithin.of_le (h : P.SmoothFrameWithin n f s x) (hm : m ≤ n) :
    P.SmoothFrameWithin m f s x :=
  h.smoothWithin.of_le hm

theorem SmoothBundleMapWithin.of_le (h : P.SmoothBundleMapWithin Q n f s x) (hm : m ≤ n) :
    P.SmoothBundleMapWithin Q m f s x :=
  h.smoothWithin.of_le hm

theorem SmoothFrameWithin.mono_of_mem_nhdsWithin (h : P.SmoothFrameWithin n f s x)
    (ht : s ∈ 𝓝[t] x) : P.SmoothFrameWithin n f t x :=
  h.smoothWithin.mono_of_mem_nhdsWithin ht

theorem SmoothBundleMapWithin.mono_of_mem_nhdsWithin (h : P.SmoothBundleMapWithin Q n f s x)
    (ht : s ∈ 𝓝[t] x) : P.SmoothBundleMapWithin Q n f t x :=
  h.smoothWithin.mono_of_mem_nhdsWithin ht

protected theorem SmoothFrameWithin.insert_self (h : P.SmoothFrameWithin n f s x) :
    P.SmoothFrameWithin n f (insert x s) x :=
  h.smoothWithin.insert_self

protected theorem SmoothBundleMapWithin.insert_self (h : P.SmoothBundleMapWithin Q n f s x) :
    P.SmoothBundleMapWithin Q n f (insert x s) x :=
  h.smoothWithin.insert_self

theorem RegularWithin.self (h : P.RegularWithin n s x) : P.frame x x = 1 := h.1

theorem smoothFrameWithin_frame : P.SmoothFrameWithin n (P.frame x) s x := by
  simp [SmoothFrameWithin, smoothWithin_const]

theorem RegularWithin.eventually_frame_insert (h : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.SmoothFrameWithin n (P.frame x) (insert x s) y := by
  rw [nhdsWithin_insert, eventually_sup]
  exact ⟨smoothFrameWithin_frame, h.2.mono fun y hy => hy.2⟩

theorem RegularWithin.eventually_self_insert (h : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.frame y y = 1 := by
  rw [nhdsWithin_insert, eventually_sup]
  exact ⟨h.self, h.2.mono fun y hy => hy.1⟩

protected theorem RegularWithin.insert_self (h : P.RegularWithin n s x) : P.RegularWithin n
    (insert x s) x := by
  refine ⟨h.1, ?_⟩
  rw [insert_idem]
  exact h.eventually_self_insert.and h.eventually_frame_insert

theorem RegularWithin.of_le (h : P.RegularWithin n s x) (hm : m ≤ n) : P.RegularWithin m s x :=
  ⟨h.self, h.2.mono fun _y hy => ⟨hy.1, hy.2.of_le hm⟩⟩

theorem RegularWithin.mono_of_mem_nhdsWithin (h : P.RegularWithin n s x) (ht : s ∈ 𝓝[t] x) :
    P.RegularWithin n t x := by
  refine ⟨h.self, ?_⟩
  have hst : ∀ᶠ y in 𝓝[insert x t] x, y ∈ insert x s := by
    rw [nhdsWithin_insert, eventually_sup, eventually_pure]
    exact ⟨mem_insert _ _, mem_of_superset ht (subset_insert _ _)⟩
  filter_upwards [h.2.filter_mono (nhdsWithin_le_of_mem ht),
    (eventually_eventually_nhdsWithin.mpr hst).filter_mono
      (nhdsWithin_mono x (subset_insert x t))] with y hy hst
  exact ⟨hy.1, hy.2.mono_of_mem_nhdsWithin hst⟩

theorem SmoothFrameWithin.mono (h : P.SmoothFrameWithin n f s x) (ht : t ⊆ s) :
    P.SmoothFrameWithin n f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

theorem SmoothBundleMapWithin.mono (h : P.SmoothBundleMapWithin Q n f s x) (ht : t ⊆ s) :
    P.SmoothBundleMapWithin Q n f t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

theorem RegularWithin.mono (h : P.RegularWithin n s x) (ht : t ⊆ s) : P.RegularWithin n t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

@[simp] theorem smoothFrameWithin_insert : P.SmoothFrameWithin n f (insert x s) x ↔ P.SmoothFrameWithin n f s x :=
  ⟨fun h => h.mono (subset_insert _ _), SmoothFrameWithin.insert_self⟩

@[simp] theorem smoothBundleMapWithin_insert : P.SmoothBundleMapWithin Q n f (insert x s) x ↔ P.SmoothBundleMapWithin Q n f s x :=
  ⟨fun h => h.mono (subset_insert _ _), SmoothBundleMapWithin.insert_self⟩

@[simp] theorem regularWithin_insert : P.RegularWithin n (insert x s) x ↔ P.RegularWithin n s x :=
  ⟨fun h => h.mono (subset_insert _ _), RegularWithin.insert_self⟩

theorem SmoothFrameAt.smoothFrameWithin (h : P.SmoothFrameAt n f x) : P.SmoothFrameWithin n f s x :=
  SmoothFrameWithin.mono h (subset_univ _)

theorem SmoothBundleMapAt.smoothBundleMapWithin (h : P.SmoothBundleMapAt Q n f x) :
    P.SmoothBundleMapWithin Q n f s x :=
  SmoothBundleMapWithin.mono h (subset_univ _)

theorem RegularAt.regularWithin (h : P.RegularAt n x) : P.RegularWithin n s x :=
  RegularWithin.mono h (subset_univ _)

theorem SmoothFrameWithin.smoothFrameAt (h : P.SmoothFrameWithin n f s x) (hs : s ∈ 𝓝 x) :
    P.SmoothFrameAt n f x :=
  h.mono_of_mem_nhdsWithin (by rwa [nhdsWithin_univ])

theorem SmoothBundleMapWithin.smoothBundleMapAt (h : P.SmoothBundleMapWithin Q n f s x)
    (hs : s ∈ 𝓝 x) : P.SmoothBundleMapAt Q n f x :=
  h.mono_of_mem_nhdsWithin (by rwa [nhdsWithin_univ])

theorem RegularWithin.regularAt (h : P.RegularWithin n s x) (hs : s ∈ 𝓝 x) : P.RegularAt n x :=
  h.mono_of_mem_nhdsWithin (by rwa [nhdsWithin_univ])

@[simp] theorem smoothFrameWithin_univ : P.SmoothFrameWithin n f univ x ↔ P.SmoothFrameAt n f x := .rfl

@[simp] theorem smoothBundleMapWithin_univ : P.SmoothBundleMapWithin Q n f univ x ↔ P.SmoothBundleMapAt Q n f x := .rfl

@[simp] theorem regularWithin_univ : P.RegularWithin n univ x ↔ P.RegularAt n x := .rfl

theorem SmoothFrameOn.smoothFrameWithin (h : P.SmoothFrameOn n f s) (hx : x ∈ s) :
    P.SmoothFrameWithin n f s x := h x hx

theorem SmoothBundleMapOn.smoothBundleMapWithin (h : P.SmoothBundleMapOn Q n f s) (hx : x ∈ s) :
    P.SmoothBundleMapWithin Q n f s x := h x hx

theorem RegularOn.regularWithin (h : P.RegularOn n s) (hx : x ∈ s) : P.RegularWithin n s x := h x hx

theorem SmoothFrameOn.smoothFrameAt (h : P.SmoothFrameOn n f s) (hs : s ∈ 𝓝 x) :
    P.SmoothFrameAt n f x :=
  (h x (mem_of_mem_nhds hs)).smoothFrameAt hs

theorem SmoothBundleMapOn.smoothBundleMapAt (h : P.SmoothBundleMapOn Q n f s) (hs : s ∈ 𝓝 x) :
    P.SmoothBundleMapAt Q n f x :=
  (h x (mem_of_mem_nhds hs)).smoothBundleMapAt hs

theorem RegularOn.regularAt (h : P.RegularOn n s) (hs : s ∈ 𝓝 x) : P.RegularAt n x :=
  (h x (mem_of_mem_nhds hs)).regularAt hs

theorem SmoothFrameOn.mono (h : P.SmoothFrameOn n f s) (ht : t ⊆ s) : P.SmoothFrameOn n f t :=
  fun x hx => (h x (ht hx)).mono ht

theorem SmoothBundleMapOn.mono (h : P.SmoothBundleMapOn Q n f s) (ht : t ⊆ s) :
    P.SmoothBundleMapOn Q n f t :=
  fun x hx => (h x (ht hx)).mono ht

theorem RegularOn.mono (h : P.RegularOn n s) (ht : t ⊆ s) : P.RegularOn n t :=
  fun x hx => (h x (ht hx)).mono ht

theorem SmoothFrame.smoothFrameAt (h : P.SmoothFrame n f) : P.SmoothFrameAt n f x := h x

theorem SmoothBundleMap.smoothBundleMapAt (h : P.SmoothBundleMap Q n f) :
    P.SmoothBundleMapAt Q n f x := h x

theorem Regular.regularAt (h : P.Regular n) : P.RegularAt n x := h x

theorem SmoothFrame.smoothFrameWithin (h : P.SmoothFrame n f) : P.SmoothFrameWithin n f s x :=
    (h x).smoothFrameWithin

theorem SmoothBundleMap.smoothBundleMapWithin (h : P.SmoothBundleMap Q n f) :
    P.SmoothBundleMapWithin Q n f s x := (h x).smoothBundleMapWithin

theorem Regular.regularWithin (h : P.Regular n) : P.RegularWithin n s x := (h x).regularWithin

theorem SmoothFrame.smoothFrameOn (h : P.SmoothFrame n f) : P.SmoothFrameOn n f s := fun _ _ => h.smoothFrameWithin

theorem SmoothBundleMap.smoothBundleMapOn (h : P.SmoothBundleMap Q n f) : P.SmoothBundleMapOn Q n f s := fun _ _ => h.smoothBundleMapWithin

theorem Regular.regularOn (h : P.Regular n) : P.RegularOn n s := fun _ _ => h.regularWithin

@[simp] theorem smoothFrameOn_univ : P.SmoothFrameOn n f univ ↔ P.SmoothFrame n f :=
  ⟨fun h x => h x trivial, SmoothFrame.smoothFrameOn⟩

@[simp] theorem smoothBundleMapOn_univ : P.SmoothBundleMapOn Q n f univ ↔ P.SmoothBundleMap Q n f :=
  ⟨fun h x => h x trivial, SmoothBundleMap.smoothBundleMapOn⟩

@[simp] theorem regularOn_univ : P.RegularOn n univ ↔ P.Regular n :=
  ⟨fun h x => h x trivial, Regular.regularOn⟩

theorem smoothFrameOn_of_locally_smoothFrameOn
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, P.SmoothFrameOn n f t) : P.SmoothFrameOn n f s := by
  intro x hx
  obtain ⟨t, ht, H⟩ := h x hx
  exact (H x (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht

theorem smoothBundleMapOn_of_locally_smoothBundleMapOn
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, P.SmoothBundleMapOn Q n f t) : P.SmoothBundleMapOn Q n f s := by
  intro x hx
  obtain ⟨t, ht, H⟩ := h x hx
  exact (H x (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht

theorem regularOn_of_locally_regularOn
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, P.RegularOn n t) : P.RegularOn n s := by
  intro x hx
  obtain ⟨t, ht, H⟩ := h x hx
  exact (H x (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht

theorem SmoothFrameAt.of_le (h : P.SmoothFrameAt n f x) (hm : m ≤ n) : P.SmoothFrameAt m f x :=
  SmoothFrameWithin.of_le h hm

theorem SmoothFrameOn.of_le (h : P.SmoothFrameOn n f s) (hm : m ≤ n) : P.SmoothFrameOn m f s :=
  fun x hx => SmoothFrameWithin.of_le (h x hx) hm

theorem SmoothFrame.of_le (h : P.SmoothFrame n f) (hm : m ≤ n) : P.SmoothFrame m f :=
  fun x => SmoothFrameWithin.of_le (h x) hm

theorem SmoothBundleMapAt.of_le (h : P.SmoothBundleMapAt Q n f x) (hm : m ≤ n) :
    P.SmoothBundleMapAt Q m f x :=
  SmoothBundleMapWithin.of_le h hm

theorem SmoothBundleMapOn.of_le (h : P.SmoothBundleMapOn Q n f s) (hm : m ≤ n) :
    P.SmoothBundleMapOn Q m f s :=
  fun x hx => SmoothBundleMapWithin.of_le (h x hx) hm

theorem SmoothBundleMap.of_le (h : P.SmoothBundleMap Q n f) (hm : m ≤ n) : P.SmoothBundleMap Q m f :=
  fun x => SmoothBundleMapWithin.of_le (h x) hm

theorem RegularAt.of_le (h : P.RegularAt n x) (hm : m ≤ n) : P.RegularAt m x :=
  RegularWithin.of_le h hm

theorem RegularOn.of_le (h : P.RegularOn n s) (hm : m ≤ n) : P.RegularOn m s :=
  fun x hx => RegularWithin.of_le (h x hx) hm

theorem Regular.of_le (h : P.Regular n) (hm : m ≤ n) : P.Regular m :=
  fun x => RegularWithin.of_le (h x) hm

theorem SmoothFrameWithin.congr_of_eventuallyEq (h : P.SmoothFrameWithin n f s x)
    (e : g =ᶠ[𝓝[s] x] f) (ex : g x = f x) : P.SmoothFrameWithin n g s x := by
  unfold SmoothFrameWithin
  apply h.smoothWithin.congr_of_eventuallyEq
  · exact e.mono fun y ey => by dsimp; rw [ey]
  · rw [ex]

theorem SmoothBundleMapWithin.congr_of_eventuallyEq (h : P.SmoothBundleMapWithin Q n f s x)
    (e : g =ᶠ[𝓝[s] x] f) (ex : g x = f x) : P.SmoothBundleMapWithin Q n g s x := by
  unfold SmoothBundleMapWithin
  apply h.smoothWithin.congr_of_eventuallyEq
  · exact e.mono fun y ey => by dsimp; rw [ey]
  · rw [ex]

theorem SmoothFrameWithin.congr_of_eventuallyEq_insert (h : P.SmoothFrameWithin n f s x)
    (e : g =ᶠ[𝓝[insert x s] x] f) : P.SmoothFrameWithin n g s x := by
  rw [nhdsWithin_insert, EventuallyEq, eventually_sup, eventually_pure] at e
  exact h.congr_of_eventuallyEq e.2 e.1

theorem SmoothBundleMapWithin.congr_of_eventuallyEq_insert (h : P.SmoothBundleMapWithin Q n f s x)
    (e : g =ᶠ[𝓝[insert x s] x] f) : P.SmoothBundleMapWithin Q n g s x := by
  rw [nhdsWithin_insert, EventuallyEq, eventually_sup, eventually_pure] at e
  exact h.congr_of_eventuallyEq e.2 e.1

theorem SmoothFrameWithin.congr_of_eventuallyEq_of_mem (h : P.SmoothFrameWithin n f s x)
    (e : g =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : P.SmoothFrameWithin n g s x :=
  h.congr_of_eventuallyEq e (e.eq_of_nhdsWithin hx)

theorem SmoothBundleMapWithin.congr_of_eventuallyEq_of_mem (h : P.SmoothBundleMapWithin Q n f s x)
    (e : g =ᶠ[𝓝[s] x] f) (hx : x ∈ s) : P.SmoothBundleMapWithin Q n g s x :=
  h.congr_of_eventuallyEq e (e.eq_of_nhdsWithin hx)

theorem SmoothFrameWithin.congr (h : P.SmoothFrameWithin n f s x) (e : ∀ y ∈ s, g y = f y)
    (ex : g x = f x) : P.SmoothFrameWithin n g s x :=
  h.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall e) ex

theorem SmoothBundleMapWithin.congr (h : P.SmoothBundleMapWithin Q n f s x)
    (e : ∀ y ∈ s, g y = f y) (ex : g x = f x) : P.SmoothBundleMapWithin Q n g s x :=
  h.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall e) ex

theorem SmoothFrameWithin.congr_of_mem (h : P.SmoothFrameWithin n f s x)
    (e : ∀ y ∈ s, g y = f y) (hx : x ∈ s) : P.SmoothFrameWithin n g s x :=
  h.congr e (e x hx)

theorem SmoothBundleMapWithin.congr_of_mem (h : P.SmoothBundleMapWithin Q n f s x)
    (e : ∀ y ∈ s, g y = f y) (hx : x ∈ s) : P.SmoothBundleMapWithin Q n g s x :=
  h.congr e (e x hx)

theorem SmoothFrameAt.congr_of_eventuallyEq (h : P.SmoothFrameAt n f x)
    (e : g =ᶠ[𝓝 x] f) : P.SmoothFrameAt n g x :=
  SmoothFrameWithin.congr_of_eventuallyEq_of_mem h (by rwa [nhdsWithin_univ]) trivial

theorem SmoothBundleMapAt.congr_of_eventuallyEq (h : P.SmoothBundleMapAt Q n f x)
    (e : g =ᶠ[𝓝 x] f) : P.SmoothBundleMapAt Q n g x :=
  SmoothBundleMapWithin.congr_of_eventuallyEq_of_mem h (by rwa [nhdsWithin_univ]) trivial

theorem SmoothFrameOn.congr (h : P.SmoothFrameOn n f s) (e : ∀ y ∈ s, g y = f y) :
    P.SmoothFrameOn n g s :=
  fun x hx => (h x hx).congr_of_mem e hx

theorem SmoothBundleMapOn.congr (h : P.SmoothBundleMapOn Q n f s) (e : ∀ y ∈ s, g y = f y) :
    P.SmoothBundleMapOn Q n g s :=
  fun x hx => (h x hx).congr_of_mem e hx

theorem RegularWithin.eventually_frame (h : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, P.SmoothFrameWithin n (P.frame x) s y :=
  h.2.mono fun _ hy => hy.2.mono (subset_insert _ _)

theorem RegularAt.eventually_frame (h : P.RegularAt n x) :
    ∀ᶠ y in 𝓝 x, P.SmoothFrameAt n (P.frame x) y := by
  simpa only [nhdsWithin_univ] using! RegularWithin.eventually_frame h

theorem RegularAt.self (h : P.RegularAt n x) : P.frame x x = 1 := h.1

theorem RegularOn.self (h : P.RegularOn n s) (hx : x ∈ s) : P.frame x x = 1 := (h x hx).self

theorem Regular.self (h : P.Regular n) (x : X) : P.frame x x = 1 := (h x).self

theorem smoothFrameAt_frame : P.SmoothFrameAt n (P.frame x) x := smoothFrameWithin_frame

/-! ## Basic algebra -/

@[simp] theorem smoothFrameWithin_one : (1 : Bundle X G).SmoothFrameWithin n f s x ↔ SmoothWithin n f s x := by
  simp [SmoothFrameWithin]

@[simp] theorem smoothFrameAt_one : (1 : Bundle X G).SmoothFrameAt n f x ↔ SmoothAt n f x := by
  exact smoothFrameWithin_one

@[simp] theorem smoothFrameOn_one : (1 : Bundle X G).SmoothFrameOn n f s ↔ SmoothOn n f s := by
  exact forall₂_congr (fun _ _ => smoothFrameWithin_one)

@[simp] theorem smoothFrame_one : (1 : Bundle X G).SmoothFrame n f ↔ Smooth n f := by
  exact forall_congr' (fun _ => smoothFrameAt_one)

@[simp] theorem smoothBundleMapWithin_one_left : SmoothBundleMapWithin 1 P n f s x ↔ P.SmoothFrameWithin n f s x := by
  simp [SmoothBundleMapWithin, SmoothFrameWithin]

@[simp] theorem smoothBundleMapAt_one_left : SmoothBundleMapAt 1 P n f x ↔ P.SmoothFrameAt n f x := by
  exact smoothBundleMapWithin_one_left

@[simp] theorem smoothBundleMapOn_one_left : SmoothBundleMapOn 1 P n f s ↔ P.SmoothFrameOn n f s := by
  exact forall₂_congr (fun _ _ => smoothBundleMapWithin_one_left)

@[simp] theorem smoothBundleMap_one_left : SmoothBundleMap 1 P n f ↔ P.SmoothFrame n f := by
  exact forall_congr' (fun _ => smoothBundleMapAt_one_left)

theorem SmoothFrameWithin.smoothBundleMapWithin (hf : P.SmoothFrameWithin n f s x) :
    SmoothBundleMapWithin 1 P n f s x := smoothBundleMapWithin_one_left.mpr hf

theorem SmoothFrameAt.smoothBundleMapAt (hf : P.SmoothFrameAt n f x) :
    SmoothBundleMapAt 1 P n f x := smoothBundleMapAt_one_left.mpr hf

theorem SmoothFrameOn.smoothBundleMapOn (hf : P.SmoothFrameOn n f s) :
    SmoothBundleMapOn 1 P n f s := smoothBundleMapOn_one_left.mpr hf

theorem SmoothFrame.smoothBundleMap (hf : P.SmoothFrame n f) : SmoothBundleMap 1 P n f :=
    smoothBundleMap_one_left.mpr hf

theorem SmoothBundleMapWithin.smoothFrameWithin (hf : SmoothBundleMapWithin 1 P n f s x) :
    P.SmoothFrameWithin n f s x := smoothBundleMapWithin_one_left.mp hf

theorem SmoothBundleMapAt.smoothFrameAt (hf : SmoothBundleMapAt 1 P n f x) :
    P.SmoothFrameAt n f x := smoothBundleMapAt_one_left.mp hf

theorem SmoothBundleMapOn.smoothFrameOn (hf : SmoothBundleMapOn 1 P n f s) :
    P.SmoothFrameOn n f s := smoothBundleMapOn_one_left.mp hf

theorem SmoothBundleMap.smoothFrame (hf : SmoothBundleMap 1 P n f) : P.SmoothFrame n f :=
    smoothBundleMap_one_left.mp hf

theorem regularWithin_one : RegularWithin (1 : Bundle X G) n s x :=
  ⟨rfl, Eventually.of_forall fun _ => ⟨rfl, smoothFrameWithin_one.mpr smoothWithin_const⟩⟩

theorem regularAt_one : RegularAt (1 : Bundle X G) n x :=
  regularWithin_one

theorem regularOn_one : RegularOn (1 : Bundle X G) n s :=
  fun _x _hx => regularWithin_one

theorem regular_one : Regular (1 : Bundle X G) n :=
  fun _x => regularWithin_one

theorem smoothBundleMapWithin_one : P.SmoothBundleMapWithin P n (fun _ => 1) s x :=
  by simp [SmoothBundleMapWithin, smoothWithin_const]

theorem smoothBundleMapAt_one : P.SmoothBundleMapAt P n (fun _ => 1) x :=
  smoothBundleMapWithin_one

theorem smoothBundleMapOn_one : P.SmoothBundleMapOn P n (fun _ => 1) s :=
  fun _x _hx => smoothBundleMapWithin_one

theorem smoothBundleMap_one : P.SmoothBundleMap P n (fun _ => 1) :=
  fun _x => smoothBundleMapWithin_one

theorem smoothBundleMapWithin_rebase : P.SmoothBundleMapWithin (P.rebase f) n f s x :=
  by simp [SmoothBundleMapWithin, mul_assoc, smoothWithin_const]

theorem smoothBundleMapAt_rebase : P.SmoothBundleMapAt (P.rebase f) n f x :=
  smoothBundleMapWithin_rebase

theorem smoothBundleMapOn_rebase : P.SmoothBundleMapOn (P.rebase f) n f s :=
  fun _x _hx => smoothBundleMapWithin_rebase

theorem smoothBundleMap_rebase : P.SmoothBundleMap (P.rebase f) n f :=
  fun _x => smoothBundleMapWithin_rebase

/-! ## Pullback -/

theorem SmoothFrameWithin.pull' (h : P.SmoothFrameWithin n f s (a y))
    (ha : SmoothWithin n a u y) (hs : ∀ᶠ z in 𝓝[u] y, a z ∈ s) :
    (P.pull a).SmoothFrameWithin n (f ∘ a) u y :=
  h.smoothWithin.comp' ha hs

theorem SmoothBundleMapWithin.pull' (h : P.SmoothBundleMapWithin Q n f s (a y))
    (ha : SmoothWithin n a u y) (hs : ∀ᶠ z in 𝓝[u] y, a z ∈ s) :
    (P.pull a).SmoothBundleMapWithin (Q.pull a) n (f ∘ a) u y :=
  h.smoothWithin.comp' ha hs

theorem RegularWithin.pull' (h : P.RegularWithin n s (a y)) (ha : SmoothWithin n a u y)
    (hs : ∀ᶠ z in 𝓝[u] y, a z ∈ s) : (P.pull a).RegularWithin n u y := by
  refine ⟨h.self, ?_⟩
  have ht : Tendsto a (𝓝[u] y) (𝓝[s] (a y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha.continuousWithinAt hs
  have hs' : ∀ᶠ z in 𝓝[insert y u] y, a z ∈ insert (a y) s := by
    rw [nhdsWithin_insert, eventually_sup, eventually_pure]
    exact ⟨mem_insert _ _, hs.mono fun _ => mem_insert_of_mem _⟩
  have le := nhdsWithin_mono y (subset_insert y u)
  filter_upwards [ht.eventually h.2, ha.insert_self.eventually.filter_mono le,
    (eventually_eventually_nhdsWithin.mpr hs').filter_mono le] with z hz ha hs
  exact ⟨hz.1, hz.2.pull' ha hs⟩

theorem SmoothFrameWithin.pull (h : P.SmoothFrameWithin n f s (a y)) (ha : SmoothWithin n a u y)
    (hs : MapsTo a u s) :
    (P.pull a).SmoothFrameWithin n (f ∘ a) u y :=
  h.pull' ha (eventually_nhdsWithin_of_forall fun _ h => hs h)

theorem SmoothBundleMapWithin.pull (h : P.SmoothBundleMapWithin Q n f s (a y))
    (ha : SmoothWithin n a u y) (hs : MapsTo a u s) :
    (P.pull a).SmoothBundleMapWithin (Q.pull a) n (f ∘ a) u y :=
  h.pull' ha (eventually_nhdsWithin_of_forall fun _ h => hs h)

theorem RegularWithin.pull (h : P.RegularWithin n s (a y)) (ha : SmoothWithin n a u y)
    (hs : MapsTo a u s) :
    (P.pull a).RegularWithin n u y :=
  h.pull' ha (eventually_nhdsWithin_of_forall fun _ h => hs h)

theorem SmoothFrameAt.pull_smoothWithin (h : P.SmoothFrameAt n f (a y)) (ha : SmoothWithin n a u y) :
    (P.pull a).SmoothFrameWithin n (f ∘ a) u y :=
  SmoothFrameWithin.pull h ha (mapsTo_univ _ _)

theorem SmoothBundleMapAt.pull_smoothWithin (h : P.SmoothBundleMapAt Q n f (a y))
    (ha : SmoothWithin n a u y) :
    (P.pull a).SmoothBundleMapWithin (Q.pull a) n (f ∘ a) u y :=
  SmoothBundleMapWithin.pull h ha (mapsTo_univ _ _)

theorem RegularAt.pull_smoothWithin (h : P.RegularAt n (a y)) (ha : SmoothWithin n a u y) :
    (P.pull a).RegularWithin n u y :=
  RegularWithin.pull h ha (mapsTo_univ _ _)

theorem SmoothFrameAt.pull (h : P.SmoothFrameAt n f (a y)) (ha : SmoothAt n a y) :
    (P.pull a).SmoothFrameAt n (f ∘ a) y :=
  h.pull_smoothWithin ha

theorem SmoothBundleMapAt.pull (h : P.SmoothBundleMapAt Q n f (a y)) (ha : SmoothAt n a y) :
    (P.pull a).SmoothBundleMapAt (Q.pull a) n (f ∘ a) y :=
  h.pull_smoothWithin ha

theorem RegularAt.pull (h : P.RegularAt n (a y)) (ha : SmoothAt n a y) :
    (P.pull a).RegularAt n y :=
  h.pull_smoothWithin ha

theorem SmoothFrameOn.pull (h : P.SmoothFrameOn n f s) (ha : SmoothOn n a u) (hs : MapsTo a u s) :
    (P.pull a).SmoothFrameOn n (f ∘ a) u :=
  fun y hy => (h _ (hs hy)).pull (ha y hy) hs

theorem SmoothBundleMapOn.pull (h : P.SmoothBundleMapOn Q n f s) (ha : SmoothOn n a u)
    (hs : MapsTo a u s) :
    (P.pull a).SmoothBundleMapOn (Q.pull a) n (f ∘ a) u :=
  fun y hy => (h _ (hs hy)).pull (ha y hy) hs

theorem RegularOn.pull (h : P.RegularOn n s) (ha : SmoothOn n a u) (hs : MapsTo a u s) :
    (P.pull a).RegularOn n u :=
  fun y hy => (h _ (hs hy)).pull (ha y hy) hs

theorem SmoothFrame.pull_smoothOn (h : P.SmoothFrame n f) (ha : SmoothOn n a u) :
    (P.pull a).SmoothFrameOn n (f ∘ a) u :=
  fun y hy => (h _).pull_smoothWithin (ha y hy)

theorem SmoothBundleMap.pull_smoothOn (h : P.SmoothBundleMap Q n f) (ha : SmoothOn n a u) :
    (P.pull a).SmoothBundleMapOn (Q.pull a) n (f ∘ a) u :=
  fun y hy => (h _).pull_smoothWithin (ha y hy)

theorem Regular.pull_smoothOn (h : P.Regular n) (ha : SmoothOn n a u) :
    (P.pull a).RegularOn n u :=
  fun y hy => (h _).pull_smoothWithin (ha y hy)

theorem SmoothFrame.pull (h : P.SmoothFrame n f) (ha : Smooth n a) :
    (P.pull a).SmoothFrame n (f ∘ a) :=
  fun y => (h _).pull (ha y)

theorem SmoothBundleMap.pull (h : P.SmoothBundleMap Q n f) (ha : Smooth n a) :
    (P.pull a).SmoothBundleMap (Q.pull a) n (f ∘ a) :=
  fun y => (h _).pull (ha y)

theorem Regular.pull (h : P.Regular n) (ha : Smooth n a) :
    (P.pull a).Regular n :=
  fun y => (h _).pull (ha y)

instance : Fact ((1 : Bundle X G).Regular n) := ⟨regular_one⟩

theorem SmoothFrameWithin.pull_of_eq (h : P.SmoothFrameWithin n f s x)
    (ha : SmoothWithin n a u y) (hs : MapsTo a u s) (he : a y = x) :
    (P.pull a).SmoothFrameWithin n (f ∘ a) u y := by
  subst x; exact h.pull ha hs

theorem SmoothBundleMapWithin.pull_of_eq (h : P.SmoothBundleMapWithin Q n f s x)
    (ha : SmoothWithin n a u y) (hs : MapsTo a u s) (he : a y = x) :
    (P.pull a).SmoothBundleMapWithin (Q.pull a) n (f ∘ a) u y := by
  subst x; exact h.pull ha hs

theorem RegularWithin.pull_of_eq (h : P.RegularWithin n s x) (ha : SmoothWithin n a u y)
    (hs : MapsTo a u s) (he : a y = x) :
    (P.pull a).RegularWithin n u y := by
  subst x; exact h.pull ha hs

theorem SmoothFrameWithin.pull'_of_eq (h : P.SmoothFrameWithin n f s x) (ha : SmoothWithin n a u y)
    (hs : ∀ᶠ z in 𝓝[u] y, a z ∈ s) (he : a y = x) :
    (P.pull a).SmoothFrameWithin n (f ∘ a) u y := by
  subst x; exact h.pull' ha hs

theorem SmoothBundleMapWithin.pull'_of_eq (h : P.SmoothBundleMapWithin Q n f s x)
    (ha : SmoothWithin n a u y)
    (hs : ∀ᶠ z in 𝓝[u] y, a z ∈ s) (he : a y = x) :
    (P.pull a).SmoothBundleMapWithin (Q.pull a) n (f ∘ a) u y := by
  subst x; exact h.pull' ha hs

theorem RegularWithin.pull'_of_eq (h : P.RegularWithin n s x) (ha : SmoothWithin n a u y)
    (hs : ∀ᶠ z in 𝓝[u] y, a z ∈ s) (he : a y = x) :
    (P.pull a).RegularWithin n u y := by
  subst x; exact h.pull' ha hs

/-! ## Products and change of group -/

theorem SmoothFrameWithin.prod (hf : P.SmoothFrameWithin n f s x)
    (hg : P'.SmoothFrameWithin n f' s x) :
    (P.prod P').SmoothFrameWithin n (fun x => (f x, f' x)) s x :=
  hf.smoothWithin.prodMk hg.smoothWithin

theorem SmoothFrameAt.prod (hf : P.SmoothFrameAt n f x) (hg : P'.SmoothFrameAt n f' x) :
    (P.prod P').SmoothFrameAt n (fun x => (f x, f' x)) x :=
  SmoothFrameWithin.prod hf hg

theorem SmoothFrameOn.prod (hf : P.SmoothFrameOn n f s) (hg : P'.SmoothFrameOn n f' s) :
    (P.prod P').SmoothFrameOn n (fun x => (f x, f' x)) s :=
  fun x hx => SmoothFrameWithin.prod (hf x hx) (hg x hx)

theorem SmoothFrame.prod (hf : P.SmoothFrame n f) (hg : P'.SmoothFrame n f') :
    (P.prod P').SmoothFrame n (fun x => (f x, f' x)) :=
  fun x => SmoothFrameWithin.prod (hf x) (hg x)

theorem SmoothBundleMapWithin.prod (hf : P.SmoothBundleMapWithin Q n f s x)
    (hg : P'.SmoothBundleMapWithin Q' n f' s x) :
    (P.prod P').SmoothBundleMapWithin (Q.prod Q') n (fun x => (f x, f' x)) s x :=
  hf.smoothWithin.prodMk hg.smoothWithin

theorem SmoothBundleMapAt.prod (hf : P.SmoothBundleMapAt Q n f x)
    (hg : P'.SmoothBundleMapAt Q' n f' x) :
    (P.prod P').SmoothBundleMapAt (Q.prod Q') n (fun x => (f x, f' x)) x :=
  SmoothBundleMapWithin.prod hf hg

theorem SmoothBundleMapOn.prod (hf : P.SmoothBundleMapOn Q n f s)
    (hg : P'.SmoothBundleMapOn Q' n f' s) :
    (P.prod P').SmoothBundleMapOn (Q.prod Q') n (fun x => (f x, f' x)) s :=
  fun x hx => SmoothBundleMapWithin.prod (hf x hx) (hg x hx)

theorem SmoothBundleMap.prod (hf : P.SmoothBundleMap Q n f) (hg : P'.SmoothBundleMap Q' n f') :
    (P.prod P').SmoothBundleMap (Q.prod Q') n (fun x => (f x, f' x)) :=
  fun x => SmoothBundleMapWithin.prod (hf x) (hg x)

theorem SmoothFrameWithin.push (h : P.SmoothFrameWithin n f s x) (ρ : G →G H) :
    (P.push ρ).SmoothFrameWithin n (fun x => ρ (f x)) s x :=
  by
    have hs : Smooth n (ρ : G → H) := ρ.smooth.of_le le_top
    simpa only [SmoothFrameWithin, frame_push, Function.comp_def, map_mul, map_inv]
      using (hs _).smoothWithin.comp h.smoothWithin (mapsTo_univ _ _)

theorem SmoothFrameAt.push (h : P.SmoothFrameAt n f x) (ρ : G →G H) :
    (P.push ρ).SmoothFrameAt n (fun x => ρ (f x)) x :=
  SmoothFrameWithin.push h ρ

theorem SmoothFrameOn.push (h : P.SmoothFrameOn n f s) (ρ : G →G H) :
    (P.push ρ).SmoothFrameOn n (fun x => ρ (f x)) s :=
  fun x hx => SmoothFrameWithin.push (h x hx) ρ

theorem SmoothFrame.push (h : P.SmoothFrame n f) (ρ : G →G H) :
    (P.push ρ).SmoothFrame n (fun x => ρ (f x)) :=
  fun x => SmoothFrameWithin.push (h x) ρ

theorem SmoothBundleMapWithin.push (h : P.SmoothBundleMapWithin Q n f s x) (ρ : G →G H) :
    (P.push ρ).SmoothBundleMapWithin (Q.push ρ) n (fun x => ρ (f x)) s x :=
  by
    have hs : Smooth n (ρ : G → H) := ρ.smooth.of_le le_top
    simpa only [SmoothBundleMapWithin, frame_push, Function.comp_def, map_mul, map_inv]
      using (hs _).smoothWithin.comp h.smoothWithin (mapsTo_univ _ _)

theorem SmoothBundleMapAt.push (h : P.SmoothBundleMapAt Q n f x) (ρ : G →G H) :
    (P.push ρ).SmoothBundleMapAt (Q.push ρ) n (fun x => ρ (f x)) x :=
  SmoothBundleMapWithin.push h ρ

theorem SmoothBundleMapOn.push (h : P.SmoothBundleMapOn Q n f s) (ρ : G →G H) :
    (P.push ρ).SmoothBundleMapOn (Q.push ρ) n (fun x => ρ (f x)) s :=
  fun x hx => SmoothBundleMapWithin.push (h x hx) ρ

theorem SmoothBundleMap.push (h : P.SmoothBundleMap Q n f) (ρ : G →G H) :
    (P.push ρ).SmoothBundleMap (Q.push ρ) n (fun x => ρ (f x)) :=
  fun x => SmoothBundleMapWithin.push (h x) ρ

theorem RegularWithin.prod (hf : P.RegularWithin n s x) (hg : P'.RegularWithin n s x) :
    (P.prod P').RegularWithin n s x :=
  ⟨Prod.ext hf.self hg.self, (hf.2.and hg.2).mono fun _ h =>
    ⟨Prod.ext h.1.1 h.2.1, h.1.2.prod h.2.2⟩⟩

theorem RegularAt.prod (hf : P.RegularAt n x) (hg : P'.RegularAt n x) :
    (P.prod P').RegularAt n x :=
  RegularWithin.prod hf hg

theorem RegularOn.prod (hf : P.RegularOn n s) (hg : P'.RegularOn n s) :
    (P.prod P').RegularOn n s :=
  fun x hx => RegularWithin.prod (hf x hx) (hg x hx)

theorem Regular.prod (hf : P.Regular n) (hg : P'.Regular n) :
    (P.prod P').Regular n :=
  fun x => RegularWithin.prod (hf x) (hg x)

theorem RegularWithin.push (h : P.RegularWithin n s x) (ρ : G →G H) :
    (P.push ρ).RegularWithin n s x :=
  ⟨by simp [h.self], h.2.mono fun _ hy => ⟨by simp [hy.1], hy.2.push ρ⟩⟩

theorem RegularAt.push (h : P.RegularAt n x) (ρ : G →G H) :
    (P.push ρ).RegularAt n x :=
  RegularWithin.push h ρ

theorem RegularOn.push (h : P.RegularOn n s) (ρ : G →G H) :
    (P.push ρ).RegularOn n s :=
  fun x hx => RegularWithin.push (h x hx) ρ

theorem Regular.push (h : P.Regular n) (ρ : G →G H) :
    (P.push ρ).Regular n :=
  fun x => RegularWithin.push (h x) ρ

/-! ## Smooth group operations -/

variable [SmoothGroup G]

theorem SmoothBundleMapWithin.mul (hf : Q.SmoothBundleMapWithin R n f s x)
    (hg : P.SmoothBundleMapWithin Q n g s x) :
    P.SmoothBundleMapWithin R n (fun x => f x * g x) s x :=
  by simpa [SmoothBundleMapWithin, mul_assoc] using hf.smoothWithin.gmul hg.smoothWithin

theorem SmoothBundleMapAt.mul (hf : Q.SmoothBundleMapAt R n f x) (hg : P.SmoothBundleMapAt Q n g x) :
    P.SmoothBundleMapAt R n (fun x => f x * g x) x :=
  SmoothBundleMapWithin.mul hf hg

theorem SmoothBundleMapOn.mul (hf : Q.SmoothBundleMapOn R n f s) (hg : P.SmoothBundleMapOn Q n g s) :
    P.SmoothBundleMapOn R n (fun x => f x * g x) s :=
  fun x hx => SmoothBundleMapWithin.mul (hf x hx) (hg x hx)

theorem SmoothBundleMap.mul (hf : Q.SmoothBundleMap R n f) (hg : P.SmoothBundleMap Q n g) :
    P.SmoothBundleMap R n (fun x => f x * g x) :=
  fun x => SmoothBundleMapWithin.mul (hf x) (hg x)

theorem SmoothBundleMapWithin.inv (hf : P.SmoothBundleMapWithin Q n f s x) :
    Q.SmoothBundleMapWithin P n (fun x => (f x)⁻¹) s x :=
  by simpa [SmoothBundleMapWithin, mul_assoc] using hf.smoothWithin.ginv

theorem SmoothBundleMapAt.inv (hf : P.SmoothBundleMapAt Q n f x) :
    Q.SmoothBundleMapAt P n (fun x => (f x)⁻¹) x :=
  SmoothBundleMapWithin.inv hf

theorem SmoothBundleMapOn.inv (hf : P.SmoothBundleMapOn Q n f s) :
    Q.SmoothBundleMapOn P n (fun x => (f x)⁻¹) s :=
  fun x hx => SmoothBundleMapWithin.inv (hf x hx)

theorem SmoothBundleMap.inv (hf : P.SmoothBundleMap Q n f) :
    Q.SmoothBundleMap P n (fun x => (f x)⁻¹) :=
  fun x => SmoothBundleMapWithin.inv (hf x)

theorem SmoothBundleMapWithin.act (hf : P.SmoothBundleMapWithin Q n f s x)
    (hg : P.SmoothFrameWithin n g s x) :
    Q.SmoothFrameWithin n (fun x => f x * g x) s x :=
  (hf.mul hg.smoothBundleMapWithin).smoothFrameWithin

theorem SmoothBundleMapAt.act (hf : P.SmoothBundleMapAt Q n f x) (hg : P.SmoothFrameAt n g x) :
    Q.SmoothFrameAt n (fun x => f x * g x) x :=
  (hf.mul hg.smoothBundleMapAt).smoothFrameAt

theorem SmoothBundleMapOn.act (hf : P.SmoothBundleMapOn Q n f s) (hg : P.SmoothFrameOn n g s) :
    Q.SmoothFrameOn n (fun x => f x * g x) s :=
  (hf.mul hg.smoothBundleMapOn).smoothFrameOn

theorem SmoothBundleMap.act (hf : P.SmoothBundleMap Q n f) (hg : P.SmoothFrame n g) :
    Q.SmoothFrame n (fun x => f x * g x) :=
  (hf.mul hg.smoothBundleMap).smoothFrame

theorem SmoothFrameWithin.inv_mul (hf : P.SmoothFrameWithin n f s x)
    (hg : P.SmoothFrameWithin n g s x) :
    SmoothWithin n (fun x => (f x)⁻¹ * g x) s x :=
  smoothFrameWithin_one.mp (hf.smoothBundleMapWithin.inv.act hg)

theorem SmoothFrameAt.inv_mul (hf : P.SmoothFrameAt n f x) (hg : P.SmoothFrameAt n g x) :
    SmoothAt n (fun x => (f x)⁻¹ * g x) x :=
  smoothFrameAt_one.mp (hf.smoothBundleMapAt.inv.act hg)

theorem SmoothFrameOn.inv_mul (hf : P.SmoothFrameOn n f s) (hg : P.SmoothFrameOn n g s) :
    SmoothOn n (fun x => (f x)⁻¹ * g x) s :=
  smoothFrameOn_one.mp (hf.smoothBundleMapOn.inv.act hg)

theorem SmoothFrame.inv_mul (hf : P.SmoothFrame n f) (hg : P.SmoothFrame n g) :
    Smooth n (fun x => (f x)⁻¹ * g x) :=
  smoothFrame_one.mp (hf.smoothBundleMap.inv.act hg)

theorem SmoothFrameWithin.mul_inv (hf : Q.SmoothFrameWithin n f s x)
    (hg : P.SmoothFrameWithin n g s x) :
    P.SmoothBundleMapWithin Q n (fun x => f x * (g x)⁻¹) s x :=
  hf.smoothBundleMapWithin.mul hg.smoothBundleMapWithin.inv

theorem SmoothFrameAt.mul_inv (hf : Q.SmoothFrameAt n f x) (hg : P.SmoothFrameAt n g x) :
    P.SmoothBundleMapAt Q n (fun x => f x * (g x)⁻¹) x :=
  hf.smoothBundleMapAt.mul hg.smoothBundleMapAt.inv

theorem SmoothFrameOn.mul_inv (hf : Q.SmoothFrameOn n f s) (hg : P.SmoothFrameOn n g s) :
    P.SmoothBundleMapOn Q n (fun x => f x * (g x)⁻¹) s :=
  hf.smoothBundleMapOn.mul hg.smoothBundleMapOn.inv

theorem SmoothFrame.mul_inv (hf : Q.SmoothFrame n f) (hg : P.SmoothFrame n g) :
    P.SmoothBundleMap Q n (fun x => f x * (g x)⁻¹) :=
  hf.smoothBundleMap.mul hg.smoothBundleMap.inv

theorem SmoothFrameWithin.mul (hf : P.SmoothFrameWithin n f s x) (hg : SmoothWithin n g s x) :
    P.SmoothFrameWithin n (fun x => f x * g x) s x :=
  hf.smoothBundleMapWithin.act (smoothFrameWithin_one.mpr hg)

theorem SmoothFrameAt.mul (hf : P.SmoothFrameAt n f x) (hg : SmoothAt n g x) :
    P.SmoothFrameAt n (fun x => f x * g x) x :=
  hf.smoothBundleMapAt.act (smoothFrameAt_one.mpr hg)

theorem SmoothFrameOn.mul (hf : P.SmoothFrameOn n f s) (hg : SmoothOn n g s) :
    P.SmoothFrameOn n (fun x => f x * g x) s :=
  hf.smoothBundleMapOn.act (smoothFrameOn_one.mpr hg)

theorem SmoothFrame.mul (hf : P.SmoothFrame n f) (hg : Smooth n g) :
    P.SmoothFrame n (fun x => f x * g x) :=
  hf.smoothBundleMap.act (smoothFrame_one.mpr hg)

theorem SmoothFrameWithin.iff (hf : P.SmoothFrameWithin n f s x) :
    P.SmoothFrameWithin n g s x ↔ SmoothWithin n (fun x => (f x)⁻¹ * g x) s x :=
  ⟨hf.inv_mul, fun h => by simpa using hf.mul h⟩

theorem SmoothFrameAt.iff (hf : P.SmoothFrameAt n f x) : P.SmoothFrameAt n g x ↔ SmoothAt n
    (fun x => (f x)⁻¹ * g x) x :=
  ⟨hf.inv_mul, fun h => by simpa using hf.mul h⟩

theorem SmoothFrameOn.iff (hf : P.SmoothFrameOn n f s) : P.SmoothFrameOn n g s ↔ SmoothOn n
    (fun x => (f x)⁻¹ * g x) s :=
  ⟨hf.inv_mul, fun h => by simpa using hf.mul h⟩

theorem SmoothFrame.iff (hf : P.SmoothFrame n f) : P.SmoothFrame n g ↔ Smooth n
    (fun x => (f x)⁻¹ * g x) :=
  ⟨hf.inv_mul, fun h => by simpa using hf.mul h⟩

theorem SmoothBundleMapWithin.coord {u : X → G} (h : P.SmoothBundleMapWithin Q n u s x)
    (hf : Q.SmoothFrameWithin n f s x) (hg : P.SmoothFrameWithin n g s x) :
    SmoothWithin n (fun x => (f x)⁻¹ * u x * g x) s x := by
  simpa only [mul_assoc] using hf.inv_mul (h.act hg)

theorem SmoothBundleMapAt.coord {u : X → G} (h : P.SmoothBundleMapAt Q n u x)
    (hf : Q.SmoothFrameAt n f x) (hg : P.SmoothFrameAt n g x) :
    SmoothAt n (fun x => (f x)⁻¹ * u x * g x) x := by
  simpa only [mul_assoc] using hf.inv_mul (h.act hg)

theorem SmoothBundleMapOn.coord {u : X → G} (h : P.SmoothBundleMapOn Q n u s)
    (hf : Q.SmoothFrameOn n f s) (hg : P.SmoothFrameOn n g s) :
    SmoothOn n (fun x => (f x)⁻¹ * u x * g x) s := by
  simpa only [mul_assoc] using hf.inv_mul (h.act hg)

theorem SmoothBundleMap.coord {u : X → G} (h : P.SmoothBundleMap Q n u)
    (hf : Q.SmoothFrame n f) (hg : P.SmoothFrame n g) :
    Smooth n (fun x => (f x)⁻¹ * u x * g x) := by
  simpa only [mul_assoc] using hf.inv_mul (h.act hg)

theorem smoothBundleMapWithin_iff {u : X → G} (hf : Q.SmoothFrameWithin n f s x)
    (hg : P.SmoothFrameWithin n g s x) :
    P.SmoothBundleMapWithin Q n u s x ↔ SmoothWithin n (fun x => (f x)⁻¹ * u x * g x) s x :=
  ⟨fun h => h.coord hf hg, fun h => by
    simpa [mul_assoc] using (hf.mul h).mul_inv hg⟩

theorem smoothBundleMapAt_iff {u : X → G} (hf : Q.SmoothFrameAt n f x) (hg : P.SmoothFrameAt n g x) :
    P.SmoothBundleMapAt Q n u x ↔ SmoothAt n (fun x => (f x)⁻¹ * u x * g x) x :=
  ⟨fun h => h.coord hf hg, fun h => by
    simpa [mul_assoc] using (hf.mul h).mul_inv hg⟩

theorem smoothBundleMapOn_iff {u : X → G} (hf : Q.SmoothFrameOn n f s) (hg : P.SmoothFrameOn n g s) :
    P.SmoothBundleMapOn Q n u s ↔ SmoothOn n (fun x => (f x)⁻¹ * u x * g x) s :=
  ⟨fun h => h.coord hf hg, fun h => by
    simpa [mul_assoc] using (hf.mul h).mul_inv hg⟩

theorem smoothBundleMap_iff {u : X → G} (hf : Q.SmoothFrame n f) (hg : P.SmoothFrame n g) :
    P.SmoothBundleMap Q n u ↔ Smooth n (fun x => (f x)⁻¹ * u x * g x) :=
  ⟨fun h => h.coord hf hg, fun h => by
    simpa [mul_assoc] using (hf.mul h).mul_inv hg⟩

theorem smoothBundleMapWithin_iff_act (hf : P.SmoothFrameWithin n f s x) :
    P.SmoothBundleMapWithin Q n g s x ↔ Q.SmoothFrameWithin n (fun x => g x * f x) s x :=
  ⟨fun h => h.act hf, fun h => by simpa using h.mul_inv hf⟩

theorem smoothBundleMapAt_iff_act (hf : P.SmoothFrameAt n f x) :
    P.SmoothBundleMapAt Q n g x ↔ Q.SmoothFrameAt n (fun x => g x * f x) x :=
  ⟨fun h => h.act hf, fun h => by simpa using h.mul_inv hf⟩

theorem smoothBundleMapOn_iff_act (hf : P.SmoothFrameOn n f s) :
    P.SmoothBundleMapOn Q n g s ↔ Q.SmoothFrameOn n (fun x => g x * f x) s :=
  ⟨fun h => h.act hf, fun h => by simpa using h.mul_inv hf⟩

theorem smoothBundleMap_iff_act (hf : P.SmoothFrame n f) :
    P.SmoothBundleMap Q n g ↔ Q.SmoothFrame n (fun x => g x * f x) :=
  ⟨fun h => h.act hf, fun h => by simpa using h.mul_inv hf⟩

/-! ## Eventual regularity and constructing good bundles -/

omit [Space X] in
private theorem mem_insert_event {p : X → Prop}
    (h : ∀ᶠ y in 𝓝[insert x s] x, p y) : p x := by
  rw [nhdsWithin_insert, eventually_sup, eventually_pure] at h
  exact h.1

/-- A single local frame suffices. -/
theorem RegularWithin.of_eventually_smoothFrameWithin
    (hf : ∀ᶠ y in 𝓝[insert x s] x, P.SmoothFrameWithin n f (insert x s) y)
    (norm : ∀ᶠ y in 𝓝[insert x s] x, P.frame y y = 1) : P.RegularWithin n s x := by
  have hi := ((mem_insert_event hf).inv_mul (g := P.frame x) smoothFrameWithin_frame).eventually
  have hn := mem_insert_event norm
  refine ⟨hn, Filter.Eventually.filter_mono (nhdsWithin_mono x (subset_insert x s)) ?_⟩
  filter_upwards [norm, hf, hi] with y hn hf hi
  exact ⟨hn, hf.iff.mpr hi⟩

theorem RegularWithin.transport (h : P.RegularWithin n s x)
    (hw : ∀ᶠ y in 𝓝[insert x s] x, P.SmoothBundleMapWithin Q n f (insert x s) y)
    (norm : ∀ᶠ y in 𝓝[insert x s] x, Q.frame y y = 1) : Q.RegularWithin n s x :=
  RegularWithin.of_eventually_smoothFrameWithin (f := fun y => f y * P.frame x y)
    ((hw.and h.eventually_frame_insert).mono fun _ h => h.1.act h.2) norm

theorem RegularOn.of_smoothFrameOn (hf : P.SmoothFrameOn n f s) (norm : ∀ x ∈ s, P.frame x x = 1) :
    P.RegularOn n s := by
  intro x hx
  apply RegularWithin.of_eventually_smoothFrameWithin (f := f) <;> rw [insert_eq_of_mem hx]
  · exact eventually_nhdsWithin_of_forall hf
  · exact eventually_nhdsWithin_of_forall norm

theorem RegularOn.transport (h : P.RegularOn n s) (hw : P.SmoothBundleMapOn Q n f s)
    (norm : ∀ x ∈ s, Q.frame x x = 1) : Q.RegularOn n s := by
  intro x hx
  apply (h x hx).transport (f := f) <;> rw [insert_eq_of_mem hx]
  · exact eventually_nhdsWithin_of_forall hw
  · exact eventually_nhdsWithin_of_forall norm

theorem Regular.transport (h : P.Regular n) (hw : P.SmoothBundleMap Q n f)
    (norm : ∀ x, Q.frame x x = 1) : Q.Regular n :=
  regularOn_univ.mp (h.regularOn.transport hw.smoothBundleMapOn (fun x _ => norm x))

theorem SmoothFrameWithin.eventually (h : P.SmoothFrameWithin n f s x) (hP : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, P.SmoothFrameWithin n f s y := by
  filter_upwards [hP.eventually_frame, h.smoothWithin.eventually] with y hy h
  exact hy.iff.mpr h

theorem SmoothBundleMapWithin.eventually (h : P.SmoothBundleMapWithin Q n f s x)
    (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, P.SmoothBundleMapWithin Q n f s y := by
  filter_upwards [hP.eventually_frame, hQ.eventually_frame, h.smoothWithin.eventually] with y hf hg h
  exact (smoothBundleMapWithin_iff hg hf).mpr h

theorem RegularWithin.eventually (h : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[s] x, P.RegularWithin n s y := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr h.eventually_frame,
    eventually_eventually_nhdsWithin.mpr h.2] with y hy hf hn
  apply RegularWithin.of_eventually_smoothFrameWithin (f := P.frame x) <;> rw [insert_eq_of_mem hy]
  · exact hf
  · exact hn.mono fun _ hz => hz.1

theorem SmoothFrameWithin.eventually_insert (h : P.SmoothFrameWithin n f s x)
    (hP : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.SmoothFrameWithin n f (insert x s) y :=
  h.insert_self.eventually hP.insert_self

theorem SmoothBundleMapWithin.eventually_insert (h : P.SmoothBundleMapWithin Q n f s x)
    (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.SmoothBundleMapWithin Q n f (insert x s) y :=
  h.insert_self.eventually hP.insert_self hQ.insert_self

theorem RegularWithin.eventually_insert (h : P.RegularWithin n s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.RegularWithin n (insert x s) y :=
  h.insert_self.eventually

theorem SmoothFrameAt.eventually (h : P.SmoothFrameAt n f x) (hP : P.RegularAt n x) :
    ∀ᶠ y in 𝓝 x, P.SmoothFrameAt n f y := by
  simpa only [nhdsWithin_univ] using! SmoothFrameWithin.eventually h hP

theorem SmoothBundleMapAt.eventually (h : P.SmoothBundleMapAt Q n f x) (hP : P.RegularAt n x)
    (hQ : Q.RegularAt n x) :
    ∀ᶠ y in 𝓝 x, P.SmoothBundleMapAt Q n f y := by
  simpa only [nhdsWithin_univ] using! SmoothBundleMapWithin.eventually h hP hQ

theorem RegularAt.eventually (h : P.RegularAt n x) :
    ∀ᶠ y in 𝓝 x, P.RegularAt n y := by
  simpa only [nhdsWithin_univ] using! RegularWithin.eventually h

theorem SmoothFrameWithin.exists_smoothFrameOn (h : P.SmoothFrameWithin n f s x)
    (hP : P.RegularWithin n s x) :
    ∃ t ∈ 𝓝[s] x, P.SmoothFrameOn n f t :=
  ⟨{y | P.SmoothFrameWithin n f s y} ∩ s, (h.eventually hP).and eventually_mem_nhdsWithin,
    fun _ hy => SmoothFrameWithin.mono hy.1 inter_subset_right⟩

theorem SmoothBundleMapWithin.exists_smoothBundleMapOn (h : P.SmoothBundleMapWithin Q n f s x)
    (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x) :
    ∃ t ∈ 𝓝[s] x, P.SmoothBundleMapOn Q n f t :=
  ⟨{y | P.SmoothBundleMapWithin Q n f s y} ∩ s, (h.eventually hP hQ).and eventually_mem_nhdsWithin,
    fun _ hy => SmoothBundleMapWithin.mono hy.1 inter_subset_right⟩

theorem RegularWithin.exists_regularOn (h : P.RegularWithin n s x) :
    ∃ t ∈ 𝓝[s] x, P.RegularOn n t :=
  ⟨{y | P.RegularWithin n s y} ∩ s, (h.eventually).and eventually_mem_nhdsWithin,
    fun _ hy => RegularWithin.mono hy.1 inter_subset_right⟩

theorem SmoothFrameAt.exists_smoothFrameOn (h : P.SmoothFrameAt n f x) (hP : P.RegularAt n x) :
    ∃ t ∈ 𝓝 x, P.SmoothFrameOn n f t := by
  simpa only [nhdsWithin_univ] using! SmoothFrameWithin.exists_smoothFrameOn h hP

theorem SmoothBundleMapAt.exists_smoothBundleMapOn (h : P.SmoothBundleMapAt Q n f x)
    (hP : P.RegularAt n x) (hQ : Q.RegularAt n x) :
    ∃ t ∈ 𝓝 x, P.SmoothBundleMapOn Q n f t := by
  simpa only [nhdsWithin_univ] using! SmoothBundleMapWithin.exists_smoothBundleMapOn h hP hQ

theorem RegularAt.exists_regularOn (h : P.RegularAt n x) :
    ∃ t ∈ 𝓝 x, P.RegularOn n t := by
  simpa only [nhdsWithin_univ] using! RegularWithin.exists_regularOn h

theorem RegularWithin.exists_smoothFrameOn_frame (h : P.RegularWithin n s x) :
    ∃ t ∈ 𝓝[s] x, P.SmoothFrameOn n (P.frame x) t :=
  smoothFrameWithin_frame.exists_smoothFrameOn h

theorem RegularAt.exists_smoothFrameOn_frame (h : P.RegularAt n x) :
    ∃ t ∈ 𝓝 x, P.SmoothFrameOn n (P.frame x) t :=
  smoothFrameAt_frame.exists_smoothFrameOn h

theorem RegularWithin.rebase (h : P.RegularWithin n s x) (g : X → G) :
    (P.rebase g).RegularWithin n s x :=
  h.transport (f := g) (Eventually.of_forall fun _ => smoothBundleMapWithin_rebase)
    (h.eventually_self_insert.mono fun y hy => by simp [hy])

theorem RegularAt.rebase (h : P.RegularAt n x) (g : X → G) : (P.rebase g).RegularAt n x :=
  RegularWithin.rebase h g

theorem RegularOn.rebase (h : P.RegularOn n s) (g : X → G) : (P.rebase g).RegularOn n s :=
  fun x hx => RegularWithin.rebase (h x hx) g

theorem Regular.rebase (h : P.Regular n) (g : X → G) : (P.rebase g).Regular n :=
  fun x => RegularWithin.rebase (h x) g

theorem SmoothFrameWithin.exists_smoothFrameOn_insert (h : P.SmoothFrameWithin n f s x)
    (hP : P.RegularWithin n s x) :
    ∃ t ∈ 𝓝[insert x s] x, P.SmoothFrameOn n f t :=
  h.insert_self.exists_smoothFrameOn hP.insert_self

theorem SmoothBundleMapWithin.exists_smoothBundleMapOn_insert
    (h : P.SmoothBundleMapWithin Q n f s x) (hP : P.RegularWithin n s x) (hQ : Q.RegularWithin n s x) :
    ∃ t ∈ 𝓝[insert x s] x, P.SmoothBundleMapOn Q n f t :=
  h.insert_self.exists_smoothBundleMapOn hP.insert_self hQ.insert_self

theorem RegularWithin.exists_regularOn_insert (h : P.RegularWithin n s x) :
    ∃ t ∈ 𝓝[insert x s] x, P.RegularOn n t :=
  h.insert_self.exists_regularOn

end Yamabe.Manifolds.Bundle

/-! ## Agreement of bundles

For congruence (e.g., of raw connection formulas) it is useful to record when two
frames agree. `P.AgreesWithin Q s x` says the chosen frames at x agree near x within s, and
likewise at y near x. Thus it's a genuine germ condition. Use `agreesWithin_pull` e.g. to
identify pullbacks along two maps whose germs agree.
-/

namespace Yamabe.Manifolds.Bundle

open Filter Topology Set

variable {X Y G H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {P Q R : Bundle X G} {P' Q' : Bundle X H}
  {s t : Set X} {x : X} {u : Set Y} {y : Y} {a b : Y → X}

@[expose] def AgreesWithin (P Q : Bundle X G) (s : Set X) (x : X) : Prop :=
  ∀ᶠ y in 𝓝[insert x s] x, P.frame y =ᶠ[𝓝[insert x s] y] Q.frame y

@[expose] def AgreesOn (P Q : Bundle X G) (s : Set X) : Prop :=
  ∀ x ∈ s, P.AgreesWithin Q s x

protected theorem AgreesWithin.rfl : P.AgreesWithin P s x :=
    Eventually.of_forall fun _ => EventuallyEq.rfl

theorem AgreesWithin.symm (h : P.AgreesWithin Q s x) : Q.AgreesWithin P s x :=
  Eventually.mono h fun _ hy => hy.symm

theorem AgreesWithin.trans (h : P.AgreesWithin Q s x) (g : Q.AgreesWithin R s x) :
    P.AgreesWithin R s x :=
  (Eventually.and h g).mono fun _ hy => hy.1.trans hy.2

theorem AgreesWithin.frame (h : P.AgreesWithin Q s x) : P.frame x =ᶠ[𝓝[insert x s] x] Q.frame x := by
  unfold AgreesWithin at h
  rw [nhdsWithin_insert, eventually_sup, eventually_pure] at h
  exact h.1

theorem AgreesWithin.self (h : P.AgreesWithin Q s x) : P.frame x x = Q.frame x x :=
  h.frame.eq_of_nhdsWithin (mem_insert _ _)

theorem AgreesWithin.mono_of_mem_nhdsWithin (h : P.AgreesWithin Q s x) (ht : s ∈ 𝓝[t] x) :
    P.AgreesWithin Q t x := by
  have hst : ∀ᶠ y in 𝓝[insert x t] x, y ∈ insert x s := by
    rw [nhdsWithin_insert, eventually_sup, eventually_pure]
    exact ⟨mem_insert _ _, mem_of_superset ht (subset_insert _ _)⟩
  unfold AgreesWithin at *
  filter_upwards [h.filter_mono (nhdsWithin_le_of_mem hst),
    eventually_eventually_nhdsWithin.mpr hst] with y hy hst
  exact hy.filter_mono (nhdsWithin_le_of_mem hst)

theorem AgreesWithin.mono (h : P.AgreesWithin Q s x) (ht : t ⊆ s) : P.AgreesWithin Q t x :=
  h.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin ht)

protected theorem AgreesWithin.insert (h : P.AgreesWithin Q s x) : P.AgreesWithin Q
    (insert x s) x := by
  rw [AgreesWithin, insert_idem]
  exact h

theorem AgreesWithin.eventually_insert (h : P.AgreesWithin Q s x) :
    ∀ᶠ y in 𝓝[insert x s] x, P.AgreesWithin Q (insert x s) y := by
  unfold AgreesWithin at *
  filter_upwards [eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr h] with y hy h
  rwa [insert_eq_of_mem hy]

theorem AgreesWithin.eventually (h : P.AgreesWithin Q s x) :
    ∀ᶠ y in 𝓝[s] x, P.AgreesWithin Q s y :=
  (h.eventually_insert.filter_mono (nhdsWithin_mono x (subset_insert x s))).mono fun _ hy =>
    hy.mono (subset_insert _ _)

theorem agreesOn_iff : P.AgreesOn Q s ↔ ∀ x ∈ s, P.frame x =ᶠ[𝓝[s] x] Q.frame x := by
  constructor
  · intro h x hx; simpa only [insert_eq_of_mem hx] using (h x hx).frame
  · intro h x hx; rw [AgreesWithin, insert_eq_of_mem hx]; exact eventually_nhdsWithin_of_forall h

protected theorem AgreesOn.rfl : P.AgreesOn P s := fun _ _ => .rfl

theorem AgreesOn.symm (h : P.AgreesOn Q s) : Q.AgreesOn P s :=
  fun x hx => (h x hx).symm

theorem AgreesOn.trans (h : P.AgreesOn Q s) (g : Q.AgreesOn R s) : P.AgreesOn R s :=
  fun x hx => (h x hx).trans (g x hx)

theorem AgreesOn.agreesWithin (h : P.AgreesOn Q s) (hx : x ∈ s) : P.AgreesWithin Q s x := h x hx

theorem AgreesOn.mono (h : P.AgreesOn Q s) (ht : t ⊆ s) : P.AgreesOn Q t :=
  fun x hx => (h x (ht hx)).mono ht

omit [TopologicalSpace X] in
theorem agreesWithin_pull (P : Bundle X G) (e : a =ᶠ[𝓝[insert y u] y] b) :
    (P.pull a).AgreesWithin (P.pull b) u y := by
  unfold AgreesWithin
  filter_upwards [e, eventually_eventually_nhdsWithin.mpr e] with z hz e
  exact e.mono fun w hw => by simp [hz, hw]

omit [TopologicalSpace X] in
theorem agreesWithin_pull_of_mem (P : Bundle X G) (e : a =ᶠ[𝓝[u] y] b) (hy : y ∈ u) :
    (P.pull a).AgreesWithin (P.pull b) u y :=
  P.agreesWithin_pull (by rwa [insert_eq_of_mem hy])

omit [TopologicalSpace X] in
theorem agreesOn_pull (P : Bundle X G) (e : EqOn a b u) : (P.pull a).AgreesOn (P.pull b) u :=
  fun _ hy => P.agreesWithin_pull_of_mem (eventually_nhdsWithin_of_forall fun _ hw => e hw) hy

theorem AgreesOn.pull (h : P.AgreesOn Q s) (ha : ContinuousOn a u) (hm : MapsTo a u s) :
    (P.pull a).AgreesOn (Q.pull a) u :=
  agreesOn_iff.mpr fun y hy =>
    (agreesOn_iff.mp h _ (hm hy)).comp_tendsto ((ha y hy).tendsto_nhdsWithin hm)

theorem AgreesWithin.pull' [Space X] [Space Y] {n : ℕ∞}
    (h : P.AgreesWithin Q s (a y)) (ha : SmoothWithin n a u y) (hm : ∀ᶠ z in 𝓝[u] y, a z ∈ s) :
    (P.pull a).AgreesWithin (Q.pull a) u y := by
  unfold AgreesWithin at *
  have hm' : ∀ᶠ z in 𝓝[insert y u] y, a z ∈ insert (a y) s := by
    rw [nhdsWithin_insert, eventually_sup, eventually_pure]
    exact ⟨mem_insert _ _, hm.mono fun _ => mem_insert_of_mem _⟩
  filter_upwards [(tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ ha.insert_self.continuousWithinAt hm').eventually h, ha.insert_self.eventually,
    eventually_eventually_nhdsWithin.mpr hm'] with z hz ha hm
  exact hz.comp_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha.continuousWithinAt hm)

theorem AgreesWithin.pull [Space X] [Space Y] {n : ℕ∞}
    (h : P.AgreesWithin Q s (a y)) (ha : SmoothWithin n a u y) (hm : MapsTo a u s) :
    (P.pull a).AgreesWithin (Q.pull a) u y :=
  h.pull' ha (eventually_nhdsWithin_of_forall fun _ hw => hm hw)

theorem AgreesWithin.push (h : P.AgreesWithin Q s x) (ρ : G → H) : (P.push ρ).AgreesWithin
    (Q.push ρ) s x :=
  Eventually.mono h fun _ hy => hy.fun_comp _

theorem AgreesWithin.prod (h : P.AgreesWithin Q s x) (g : P'.AgreesWithin Q' s x) :
    (P.prod P').AgreesWithin (Q.prod Q') s x :=
  (Eventually.and h g).mono fun _ hy =>
    (hy.1.and hy.2).mono fun _ hz => Prod.ext hz.1 hz.2

theorem AgreesOn.push (h : P.AgreesOn Q s) (ρ : G → H) : (P.push ρ).AgreesOn (Q.push ρ) s :=
  fun x hx => (h x hx).push ρ

theorem AgreesOn.prod (h : P.AgreesOn Q s) (g : P'.AgreesOn Q' s) :
    (P.prod P').AgreesOn (Q.prod Q') s :=
  fun x hx => (h x hx).prod (g x hx)

variable [Space X] [Group G] [TopologicalSpace G] [Space G]
  {f : X → G} {n : ℕ∞} {S : Bundle X G}

theorem AgreesWithin.smoothFrameWithin (h : P.AgreesWithin Q s x)
    (hf : P.SmoothFrameWithin n f s x) : Q.SmoothFrameWithin n f s x := by
  unfold SmoothFrameWithin
  apply hf.smoothWithin.congr_of_eventuallyEq
  · exact (h.frame.filter_mono (nhdsWithin_mono x (subset_insert x s))).mono fun _ hy =>
      by dsimp; rw [hy]
  · rw [h.self]

theorem AgreesWithin.smoothBundleMapWithin (h : P.AgreesWithin Q s x) (g : R.AgreesWithin S s x)
    (hf : P.SmoothBundleMapWithin R n f s x) :
    Q.SmoothBundleMapWithin S n f s x := by
  unfold SmoothBundleMapWithin
  apply hf.smoothWithin.congr_of_eventuallyEq
  · exact ((h.frame.and g.frame).filter_mono (nhdsWithin_mono x (subset_insert x s))).mono
      fun _ hy => by dsimp; rw [hy.1, hy.2]
  · rw [h.self, g.self]

theorem AgreesWithin.smoothBundleMapWithin_one (h : P.AgreesWithin Q s x) :
    P.SmoothBundleMapWithin Q n (fun _ => 1) s x :=
  AgreesWithin.smoothBundleMapWithin .rfl h Bundle.smoothBundleMapWithin_one

theorem AgreesWithin.regularWithin (h : P.AgreesWithin Q s x) (hp : P.RegularWithin n s x) :
    Q.RegularWithin n s x := by
  refine ⟨h.self.symm.trans hp.self, ?_⟩
  have le := nhdsWithin_mono x (subset_insert x s)
  filter_upwards [hp.2, h.eventually_insert.filter_mono le, h.frame.filter_mono le,
    (eventually_eventually_nhdsWithin.mpr h.frame).filter_mono le] with y hy h e he
  exact ⟨h.self.symm.trans hy.1, (h.smoothFrameWithin hy.2).congr_of_eventuallyEq
    (EventuallyEq.symm he) e.symm⟩

theorem AgreesOn.smoothFrameOn (h : P.AgreesOn Q s) (hf : P.SmoothFrameOn n f s) :
    Q.SmoothFrameOn n f s :=
  fun x hx => (h x hx).smoothFrameWithin (hf x hx)

theorem AgreesOn.smoothBundleMapOn (h : P.AgreesOn Q s) (g : R.AgreesOn S s)
    (hf : P.SmoothBundleMapOn R n f s) :
    Q.SmoothBundleMapOn S n f s :=
  fun x hx => (h x hx).smoothBundleMapWithin (g x hx) (hf x hx)

theorem AgreesOn.smoothBundleMapOn_one (h : P.AgreesOn Q s) : P.SmoothBundleMapOn Q n
    (fun _ => 1) s :=
  fun x hx => (h x hx).smoothBundleMapWithin_one

theorem AgreesOn.regularOn (h : P.AgreesOn Q s) (hp : P.RegularOn n s) : Q.RegularOn n s :=
  fun x hx => (h x hx).regularWithin (hp x hx)

end Yamabe.Manifolds.Bundle

end

end OAI
