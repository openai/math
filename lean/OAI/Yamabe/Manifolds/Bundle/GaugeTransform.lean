module

public import OAI.Yamabe.Manifolds.ProductModel
import OAI.Yamabe.Manifolds.Lie.LogDerivative
public import OAI.Yamabe.Manifolds.Bundle.Connection
public import OAI.Yamabe.Manifolds.Bundle.Basic
public import Mathlib.Tactic.Abel

namespace OAI

/-!
# Gauge action and connection pullback

 Some key points:

* `potentialWithin` computes the potential even for an arbitrary (not necessarily smooth)
  connection. Key transformation law `potentialWithin_change`: changing from one smooth
  frame to another transforms potentials by the usual gauge action on a trivial
  bundle; this will give a frame-independent regularity criterion.
* Gauge action is affine (see `gaugeWithin_sub_gaugeWithin`, `gaugeWithin_add`), and respects
  compositions of smooth bundle isomorphisms (`gaugeWithin_gaugeWithin`).
  It commutes with change of structure group (`gaugeWithin_push`) and base change
  (`gaugeWithin_pullWithin`).
* Locally we can always kill the potential at a point: `normal_frame`.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Set Filter Topology

namespace Yamabe.Manifolds
variable {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {Y : Type*} [TopologicalSpace Y] [Space Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Model Y F]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Connection

variable {f : X → Y} {s : Set X} {t : Set Y} {x : X}

theorem pullWithin_apply (A : Y → F →L[ℝ] V) : pullWithin f s A x =
    A (f x) ∘L diffWithin f s x := rfl

theorem pullWithin_zero :
    pullWithin f s (0 : Y → F →L[ℝ] V) = 0 := by
  ext; simp [pullWithin]

theorem pullWithin_add (A B : Y → F →L[ℝ] V) :
    pullWithin f s (A + B) = pullWithin f s A + pullWithin f s B := by
  ext; simp [pullWithin]

theorem pullWithin_id [RegularModel X 1] (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (A : X → E →L[ℝ] V) :
    pullWithin id s A x = A x := by
  ext; simp [pullWithin, diffWithin_id hx hs]

variable {Z : Type*} [TopologicalSpace Z] [Space Z]
  {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] [Model Z J]

theorem pullWithin_comp' [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1] {g : Y → Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (_ht : UniqueDiffOnLeaves t)
    (hg : SmoothWithin 1 g t (f x)) (hf : SmoothWithin 1 f s x)
    (hm : ∀ᶠ y in 𝓝[s] x, f y ∈ t)
    (A : Z → J →L[ℝ] V) :
    pullWithin (g ∘ f) s A x = pullWithin f s (pullWithin g t A) x := by
  simp only [pullWithin, Function.comp_apply, diffWithin_comp' hx hs hg hf hm]
  rfl

theorem pullWithin_comp [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1] {g : Y → Z}
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hg : SmoothWithin 1 g t (f x)) (hf : SmoothWithin 1 f s x)
    (hm : MapsTo f s t)
    (A : Z → J →L[ℝ] V) :
    pullWithin (g ∘ f) s A x = pullWithin f s (pullWithin g t A) x :=
  pullWithin_comp' hx hs ht hg hf (eventually_mem_nhdsWithin.mono fun _ hy => hm hy) A

theorem push_apply (ρ : G →G H) (A : Connection X G) :
    push ρ A x = ρ.dLie ∘L A x := rfl

theorem push_zero (ρ : G →G H) :
    push ρ (0 : Connection X G) = 0 := by
  ext; simp [push]

theorem push_add (ρ : G →G H) (A B : Connection X G) :
    push ρ (A + B) = push ρ A + push ρ B := by
  ext; simp [push]

theorem pullWithin_push (ρ : G →G H) (A : Connection Y G) :
    pullWithin f s (push ρ A) = push ρ (pullWithin f s A) := by
  funext; rfl

variable {K : Type*} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]

theorem push_comp (σ : H →G K) (ρ : G →G H) (A : Connection X G) :
    push (σ.comp ρ) A = push σ (push ρ A) := by
  funext; simp [push, SmoothGroupHom.dLie_comp]; rfl

theorem pull_comp [RegularModel X 1] [RegularModel Y 1] [RegularModel Z 1] {g : Y → Z}
    (hg : Smooth 1 g) (hf : Smooth 1 f)
    (A : Z → J →L[ℝ] V) :
    pull (g ∘ f) A = pull f (pull g A) :=
  funext fun x => pullWithin_comp (mem_univ x) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hg _) (hf _) (mapsTo_univ ..) A

@[simp] theorem pull_id [RegularModel X 1] (A : X → E →L[ℝ] V) : pull id A = A :=
  funext fun x => pullWithin_id (mem_univ x) uniqueDiffOnLeaves_univ A

variable [RegularModel X 1] [RegularModel Y 1] {g : X → Y} {A B : Y → F →L[ℝ] V}

omit [RegularModel Y 1] in
theorem pullWithin_congr (hx : x ∈ s) (hf : f =ᶠ[𝓝[s] x] g) (hA : A (f x) = B (f x)) :
    pullWithin f s A x = pullWithin g s B x := by
  rw [pullWithin_apply, pullWithin_apply, hA, hf.eq_of_nhdsWithin hx, diffWithin_congr hx hf]

theorem pullWithin_mono_of_mem_nhdsWithin {r : Set X}
    (hx : x ∈ r) (hr : UniqueDiffOnLeaves r) (_hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hf : SmoothWithin 1 f s x) :
    pullWithin f r A x = pullWithin f s A x := by
  simp only [pullWithin_apply, diffWithin_mono_uniqueDiffWithinLeaf (hr.uniqueDiffWithinLeaf hx) hf hrs]

omit [RegularModel Y 1] in
theorem pullWithin_congr_set {r : Set X} (h : s =ᶠ[𝓝 x] r) :
    pullWithin f s A x = pullWithin f r A x := by
  simp only [pullWithin_apply, diffWithin_congr_set _ h]

omit [RegularModel Y 1] in
theorem pullWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    pullWithin f s A x = pull f A x :=
  pullWithin_congr_set (eventuallyEqSet_univ.mpr hs)

end Connection

open scoped LieCharts
namespace Bundle

variable {P Q R : Bundle X G} {g u v : X → G} {A B : Connection X G} {s : Set X} {x : X}

/-- Gauge only needs the value of A at a point. -/
theorem gaugeWithin_congr_right (h : A x = B x) :
    P.gaugeWithin Q u A s x = P.gaugeWithin Q u B s x := by
  simp only [gaugeWithin, h]

theorem gaugeWithin_sub_gaugeWithin :
    P.gaugeWithin Q u B s x - P.gaugeWithin Q u A s x =
      (Lie.Ad G (u x)).toContinuousLinearMap ∘L (B x - A x) := by
  ext; simp [gaugeWithin]

theorem gaugeWithin_add :
    P.gaugeWithin Q u (A + B) s x =
      P.gaugeWithin Q u A s x + (Lie.Ad G (u x)).toContinuousLinearMap ∘L B x := by
  ext; simp [gaugeWithin]; abel

/-- Equality of connections at a point can be tested after gauge. -/
theorem gaugeWithin_inj :
    P.gaugeWithin Q u A s x = P.gaugeWithin Q u B s x ↔ A x = B x := by
  simp only [gaugeWithin, add_left_inj]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  ext z
  exact (Lie.Ad G (u x)).injective (DFunLike.congr_fun h z)

theorem potentialWithin_congr_right (h : A x = B x) :
    P.potentialWithin g A s x = P.potentialWithin g B s x :=
  gaugeWithin_congr_right h

theorem potentialWithin_inj :
    P.potentialWithin g A s x = P.potentialWithin g B s x ↔ A x = B x :=
  gaugeWithin_inj

theorem potentialWithin_add :
    P.potentialWithin g (A + B) s x =
      P.potentialWithin g A s x + (Lie.Ad G (g x)⁻¹).toContinuousLinearMap ∘L B x :=
  gaugeWithin_add

theorem potentialWithin_sub_potentialWithin :
    P.potentialWithin g B s x - P.potentialWithin g A s x =
      (Lie.Ad G (g x)⁻¹).toContinuousLinearMap ∘L (B x - A x) :=
  gaugeWithin_sub_gaugeWithin

omit [TopologicalSpace X] [Space X] [TopologicalSpace G] [Space G] [LieGroup G] in
private theorem one_frame (x : X) : (1 : Bundle X G).frame x = 1 := rfl

private theorem logDerivativeWithin_one : Lie.logDerivativeWithin (1 : X → G) s x = 0 :=
    diffWithin_const ..

/-- Gauge action from trivial bundle. -/
theorem one_gaugeWithin :
    (1 : Bundle X G).gaugeWithin 1 u A s x =
      (Lie.Ad G (u x)).toContinuousLinearMap ∘L A x +
        Lie.logDerivativeWithin u⁻¹ s x := by
  simp [gaugeWithin, one_frame]

theorem potentialWithin_apply :
    P.potentialWithin g A s x =
      (Lie.Ad G (g x)⁻¹).toContinuousLinearMap ∘L A x +
        Lie.logDerivativeWithin ((P.frame x)⁻¹ * g) s x := by
  simp [potentialWithin, gaugeWithin, one_frame]

@[simp] theorem gaugeWithin_one :
    P.gaugeWithin P 1 A s = A := by
  ext
  simp [gaugeWithin, logDerivativeWithin_one]

@[simp] theorem one_potentialWithin_one :
    (1 : Bundle X G).potentialWithin 1 A s = A := by
  simp [potentialWithin]

theorem potentialWithin_frame_self (h : P.frame x x = 1) :
    P.potentialWithin (P.frame x) A s x = A x := by
  ext; simp [potentialWithin_apply, h, logDerivativeWithin_one]

theorem gaugeWithin_rebase :
    P.gaugeWithin (P.rebase u) u A s x =
      (Lie.Ad G (u x)).toContinuousLinearMap ∘L A x := by
  have h : (P.frame x)⁻¹ * u⁻¹ * (P.rebase u).frame x = fun _ => (u x)⁻¹ := by
    ext; simp [mul_assoc]
  simp [gaugeWithin, h, Lie.logDerivativeWithin, diffWithin_const]

variable [RegularModel X 1]

theorem gaugeWithin_congr (hx : x ∈ s) (hu : u =ᶠ[𝓝[s] x] v) (hA : A x = B x) :
    P.gaugeWithin Q u A s x = P.gaugeWithin Q v B s x := by
  simp only [gaugeWithin, hu.eq_of_nhdsWithin hx, hA]
  congr 1
  apply diffWithin_congr hx
  filter_upwards [hu] with y hy
  simp [hy]

theorem gaugeWithin_mono_of_mem_nhdsWithin {r : Set X} (hx : x ∈ r) (hr : UniqueDiffOnLeaves r)
    (_hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hu : P.SmoothBundleMapWithin Q 1 u s x) :
    P.gaugeWithin Q u A r x = P.gaugeWithin Q u A s x := by
  simp only [gaugeWithin]
  exact congrArg (_ + ·) (diffWithin_mono_uniqueDiffWithinLeaf (hr.uniqueDiffWithinLeaf hx) hu.inv hrs)

theorem potentialWithin_congr (hx : x ∈ s) (hu : u =ᶠ[𝓝[s] x] v) (hA : A x = B x) :
    P.potentialWithin u A s x = P.potentialWithin v B s x :=
  gaugeWithin_congr hx hu.inv hA

theorem potentialWithin_mono_of_mem_nhdsWithin {r : Set X} (hx : x ∈ r)
    (hr : UniqueDiffOnLeaves r) (hs : UniqueDiffOnLeaves s)
    (hrs : s ∈ 𝓝[r] x) (hg : P.SmoothFrameWithin 1 g s x) :
    P.potentialWithin g A r x = P.potentialWithin g A s x :=
  gaugeWithin_mono_of_mem_nhdsWithin hx hr hs hrs hg.smoothBundleMapWithin.inv

theorem gaugeWithin_gaugeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (_hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x) (hR : R.RegularWithin 1 s x)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) (hv : Q.SmoothBundleMapWithin R 1 v s x)
    (A : Connection X G) :
    Q.gaugeWithin R v (P.gaugeWithin Q u A s) s x =
      P.gaugeWithin R (v * u) A s x := by
  have hu' : SmoothWithin 1 ((P.frame x)⁻¹ * u⁻¹ * Q.frame x) s x := hu.inv
  have hv' : SmoothWithin 1 ((Q.frame x)⁻¹ * v⁻¹ * R.frame x) s x := hv.inv
  simp only [gaugeWithin]
  rw [show (P.frame x)⁻¹ * (v * u)⁻¹ * R.frame x =
      ((P.frame x)⁻¹ * u⁻¹ * Q.frame x) * ((Q.frame x)⁻¹ * v⁻¹ * R.frame x) by simp [mul_assoc],
    show Lie.logDerivativeWithin (((P.frame x)⁻¹ * u⁻¹ * Q.frame x) * ((Q.frame x)⁻¹ * v⁻¹ * R.frame x)) s x = _ from
      Lie.logDerivativeWithin_mul hx hs hu' hv']
  ext
  simp [hQ.self, hR.self, add_assoc]

theorem gaugeWithin_inv_gaugeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) (A : Connection X G) :
    Q.gaugeWithin P u⁻¹ (P.gaugeWithin Q u A s) s x = A x := by
  rw [gaugeWithin_gaugeWithin hx hs hP hQ hP hu (v := u⁻¹) hu.inv]
  simp

theorem potentialWithin_gaugeWithin (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) (hg : P.SmoothFrameWithin 1 g s x)
    (A : Connection X G) :
    Q.potentialWithin (u * g) (P.gaugeWithin Q u A s) s x =
      P.potentialWithin g A s x := by
  rw [potentialWithin, potentialWithin, gaugeWithin_gaugeWithin hx hs hP hQ regularWithin_one hu
    (v := (u * g)⁻¹) (hu.mul hg.smoothBundleMapWithin).inv]
  simp

/-- Change of potential. -/
theorem potentialWithin_change (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x)
    (hu : P.SmoothFrameWithin 1 u s x) (hv : P.SmoothFrameWithin 1 v s x)
    (A : Connection X G) :
    P.potentialWithin v A s x =
      (1 : Bundle X G).gaugeWithin 1 (v⁻¹ * u) (P.potentialWithin u A s) s x := by
  rw [potentialWithin, potentialWithin, gaugeWithin_gaugeWithin hx hs hP regularWithin_one regularWithin_one (u := u⁻¹) hu.smoothBundleMapWithin.inv
    (v := v⁻¹ * u) (hv.smoothBundleMapWithin.inv.mul hu.smoothBundleMapWithin)]
  simp

theorem gaugeWithin_eq_iff (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) :
    P.gaugeWithin Q u A s x = B x ↔ Q.gaugeWithin P u⁻¹ B s x = A x := by
  rw [← gaugeWithin_inj (P := Q) (Q := P) (u := u⁻¹) (s := s),
    gaugeWithin_inv_gaugeWithin hx hs hP hQ hu, eq_comm]

/-- Coordinate expression for a gauge transform using arbitrary frames. -/
theorem potentialWithin_gaugeWithin_change {g' : X → G} (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularWithin 1 s x) (hQ : Q.RegularWithin 1 s x)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) (hg : P.SmoothFrameWithin 1 g s x) (hg' : Q.SmoothFrameWithin 1 g' s x)
    (A : Connection X G) :
    Q.potentialWithin g' (P.gaugeWithin Q u A s) s x =
      (1 : Bundle X G).gaugeWithin 1 (g'⁻¹ * u * g) (P.potentialWithin g A s) s x := by
  rw [potentialWithin_change hx hs hQ (u := u * g) (hu.act hg) hg', mul_assoc]
  exact gaugeWithin_congr_right (potentialWithin_gaugeWithin hx hs hP hQ hu hg A)

theorem gaugeWithin_push (ρ : G →G H) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hu : P.SmoothBundleMapWithin Q 1 u s x) (A : Connection X G) :
    (P.push ρ).gaugeWithin (Q.push ρ) (ρ ∘ u) (Connection.push ρ A) s x =
      Connection.push ρ (P.gaugeWithin Q u A s) x := by
  have hu' : SmoothWithin 1 ((P.frame x)⁻¹ * u⁻¹ * Q.frame x) s x := hu.inv
  simp only [gaugeWithin, Connection.push_apply]
  rw [show ((P.push ρ).frame x)⁻¹ * (ρ ∘ u)⁻¹ * (Q.push ρ).frame x =
      ρ ∘ ((P.frame x)⁻¹ * u⁻¹ * Q.frame x) by ext; simp,
    show Lie.logDerivativeWithin (_ ∘ _) _ _ = _ from Lie.logDerivativeWithin_hom ρ hx hs hu']
  ext; simp [ρ.dLie_Ad]

theorem potentialWithin_push (ρ : G →G H) (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : P.SmoothFrameWithin 1 g s x) (A : Connection X G) :
    (P.push ρ).potentialWithin (ρ ∘ g) (Connection.push ρ A) s x =
      Connection.push ρ (P.potentialWithin g A s) x := by
  rw [potentialWithin, potentialWithin, ← gaugeWithin_push ρ hx hs (u := g⁻¹) hg.smoothBundleMapWithin.inv,
    show ρ ∘ g⁻¹ = (ρ ∘ g)⁻¹ by ext; simp,
    show (1 : Bundle X G).push ρ = 1 by ext; simp]

variable {f : Y → X} {y : Y} {t : Set Y} [RegularModel Y 1]

theorem gaugeWithin_pullWithin' (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (_hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hu : P.SmoothBundleMapWithin Q 1 u s (f y)) (A : Connection X G) :
    (P.pull f).gaugeWithin (Q.pull f) (u ∘ f) (Connection.pullWithin f t A) t y =
      Connection.pullWithin f t (P.gaugeWithin Q u A s) y := by
  have hu' : SmoothWithin 1 ((P.frame (f y))⁻¹ * u⁻¹ * Q.frame (f y)) s (f y) := hu.inv
  simp only [gaugeWithin, Connection.pullWithin_apply]
  rw [show ((P.pull f).frame y)⁻¹ * (u ∘ f)⁻¹ * (Q.pull f).frame y =
      ((P.frame (f y))⁻¹ * u⁻¹ * Q.frame (f y)) ∘ f by rfl,
    Lie.logDerivativeWithin, diffWithin_comp' hy ht hu' hf hm]
  ext; rfl

theorem potentialWithin_pullWithin' (hy : y ∈ t) (ht : UniqueDiffOnLeaves t)
    (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : ∀ᶠ z in 𝓝[t] y, f z ∈ s)
    (hg : P.SmoothFrameWithin 1 g s (f y)) (A : Connection X G) :
    (P.pull f).potentialWithin (g ∘ f) (Connection.pullWithin f t A) t y =
      Connection.pullWithin f t (P.potentialWithin g A s) y :=
  gaugeWithin_pullWithin' hy ht hs hf hm hg.smoothBundleMapWithin.inv A

theorem gaugeWithin_pullWithin (hy : y ∈ t) (ht : UniqueDiffOnLeaves t) (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : MapsTo f t s)
    (hu : P.SmoothBundleMapWithin Q 1 u s (f y)) (A : Connection X G) :
    (P.pull f).gaugeWithin (Q.pull f) (u ∘ f) (Connection.pullWithin f t A) t y =
      Connection.pullWithin f t (P.gaugeWithin Q u A s) y :=
  gaugeWithin_pullWithin' hy ht hs hf
    (eventually_mem_nhdsWithin.mono fun _ hz => hm hz) hu A

theorem potentialWithin_pullWithin (hy : y ∈ t) (ht : UniqueDiffOnLeaves t)
    (hs : UniqueDiffOnLeaves s)
    (hf : SmoothWithin 1 f t y) (hm : MapsTo f t s)
    (hg : P.SmoothFrameWithin 1 g s (f y)) (A : Connection X G) :
    (P.pull f).potentialWithin (g ∘ f) (Connection.pullWithin f t A) t y =
      Connection.pullWithin f t (P.potentialWithin g A s) y :=
  potentialWithin_pullWithin' hy ht hs hf
    (eventually_mem_nhdsWithin.mono fun _ hz => hm hz) hg A

/-- Normal gauge. -/
theorem normal_frame (P : Bundle X G) (n : ℕ∞) [RegularModel X n]
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.frame x x = 1) (A : Connection X G) :
    ∃ g, P.SmoothFrameWithin n g s x ∧ g x = 1 ∧ P.potentialWithin g A s x = 0 := by
  let L := -A x
  let k (z : E) := L z - L (coord x x)
  let b := k ∘ coord x
  let h := Lie.exp G ∘ b
  have hk (m : ℕ∞) : Smooth m k := (smooth_id.clm L).sub smooth_const
  have hb (m : ℕ∞) [RegularModel X m] : SmoothAt m b x := (hk m).smoothAt.comp (smoothAt_coord_self x)
  have hb0 : b x = 0 := sub_self _
  have hd : Lie.logDerivativeWithin h s x = L := by
    have dk : diff k (coord x x) = L := by
      rw [diff_selfModel]
      exact (L.hasFDerivAt.sub_const _).fderiv
    unfold Lie.logDerivativeWithin h
    rw [diffWithin_comp_smoothAt hx hs ((Lie.smooth_exp G).of_le le_top).smoothAt (hb 1).smoothWithin, hb0,
      show diff (Lie.exp G) 0 = _ from Lie.logDerivative_exp_zero G]
    rw [diffWithin_eq_diff hx hs (hb 1)]
    unfold b
    rw [diff_comp (hk 1).smoothAt (smoothAt_coord_self x), diff_coord_self, dk]
    rfl
  have e : (P.frame x * h) x = 1 := by simp [h, hb0, hP]
  refine ⟨P.frame x * h, ?_, e, ?_⟩
  · change SmoothWithin n ((P.frame x)⁻¹ * (P.frame x * h)) s x
    rw [inv_mul_cancel_left]
    exact SmoothWithin.lie_exp G (hb n).smoothWithin
  · rw [potentialWithin_apply, inv_mul_cancel_left, hd, e]
    ext
    simp [L]

theorem gaugeWithin_congr_set {r : Set X} (h : s =ᶠ[𝓝 x] r) :
    P.gaugeWithin Q u A s x = P.gaugeWithin Q u A r x := by
  simp only [gaugeWithin, Lie.logDerivativeWithin, diffWithin_congr_set _ h]

theorem gaugeWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    P.gaugeWithin Q u A s x = P.gauge Q u A x :=
  gaugeWithin_congr_set (eventuallyEqSet_univ.mpr hs)

theorem potentialWithin_congr_set {r : Set X} (h : s =ᶠ[𝓝 x] r) :
    P.potentialWithin g A s x = P.potentialWithin g A r x :=
  gaugeWithin_congr_set h

theorem potentialWithin_of_mem_nhds (hs : s ∈ 𝓝 x) :
    P.potentialWithin g A s x = P.potential g A x :=
  potentialWithin_congr_set (eventuallyEqSet_univ.mpr hs)

theorem gauge_gauge
    (hP : P.Regular 1) (hQ : Q.Regular 1) (hR : R.Regular 1)
    (hu : P.SmoothBundleMap Q 1 u) (hv : Q.SmoothBundleMap R 1 v)
    (A : Connection X G) :
    Q.gauge R v (P.gauge Q u A) =
      P.gauge R (v * u) A :=
  funext fun x => gaugeWithin_gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hQ x) (hR x) (hu x) (hv x) A

theorem gauge_inv_gauge
    (hP : P.Regular 1) (hQ : Q.Regular 1)
    (hu : P.SmoothBundleMap Q 1 u) (A : Connection X G) :
    Q.gauge P u⁻¹ (P.gauge Q u A) = A :=
  funext fun x => gaugeWithin_inv_gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ (hP x) (hQ x) (hu x) A

theorem gauge_push (ρ : G →G H)
    (hu : P.SmoothBundleMap Q 1 u) (A : Connection X G) :
    (P.push ρ).gauge (Q.push ρ) (ρ ∘ u) (Connection.push ρ A) =
      Connection.push ρ (P.gauge Q u A) :=
  funext fun x => gaugeWithin_push ρ (mem_univ x) uniqueDiffOnLeaves_univ (hu x) A

theorem gauge_pull (hf : Smooth 1 f) (hu : P.SmoothBundleMap Q 1 u) (A : Connection X G) :
    (P.pull f).gauge (Q.pull f) (u ∘ f) (Connection.pull f A) =
      Connection.pull f (P.gauge Q u A) :=
  funext fun y => gaugeWithin_pullWithin (mem_univ y) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ (hf y) (mapsTo_univ ..) (hu _) A

end Bundle
end Yamabe.Manifolds

end

end OAI
