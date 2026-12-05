module

public import OAI.Yamabe.Manifolds.Bundle.ParallelTransport
public import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.Lie.Model
public import OAI.Yamabe.Manifolds.ChartCalculus
public import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Constancy
import Mathlib.Tactic.Group

namespace OAI

/-!
# Horizontal frames
-/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

open scoped LieCharts

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

section

variable [RegularModel X 1] {P Q : Bundle X G} {A B : Connection X G}
  {f g : X → G} {s : Set X} {x : X}

/-- Pointwise horizontality condition. -/
structure ParallelWithin (P : Bundle X G) (A : Connection X G) (f : X → G)
    (s : Set X) (x : X) : Prop where
  smoothFrameWithin : P.SmoothFrameWithin 1 f s x
  potential : P.potentialWithin f A s x = 0

omit [RegularModel X 1] in
theorem Parallel.par (h : P.Parallel A f s) (x : X) (hx : x ∈ s) :
    P.ParallelWithin A f s x :=
  ⟨h.smoothFrameOn x hx, h.potential x hx⟩

omit [RegularModel X 1] in
theorem parallel_mk (h : ∀ x ∈ s, P.ParallelWithin A f s x) :
    P.Parallel A f s :=
  ⟨fun x hx => (h x hx).smoothFrameWithin, fun x hx => (h x hx).potential⟩

theorem ParallelWithin.congr (h : P.ParallelWithin A f s x) (hx : x ∈ s)
    (hg : g =ᶠ[𝓝[s] x] f) (hA : B x = A x) :
    P.ParallelWithin B g s x :=
  ⟨h.smoothFrameWithin.congr_of_eventuallyEq hg (hg.self_of_nhdsWithin hx),
    (potentialWithin_congr hx hg hA).trans h.potential⟩

theorem Parallel.congr (h : P.Parallel A f s) (hg : EqOn g f s) (hA : EqOn B A s) :
    P.Parallel B g s :=
  parallel_mk fun x hx => (h.par x hx).congr hx
    (eventually_mem_nhdsWithin.mono fun _ hy => hg hy) (hA hx)

theorem parallelW_iff (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x)
    (hf : P.SmoothFrameWithin 1 f s x) (hg : P.SmoothFrameWithin 1 g s x) :
    P.ParallelWithin A f s x ↔
    Lie.logDerivativeWithin (f⁻¹ * g) s x = P.potentialWithin g A s x := by
  have e : (1 : Bundle X G).gaugeWithin 1 (g⁻¹ * f) 0 s x =
      Lie.logDerivativeWithin (f⁻¹ * g) s x := by
    rw [one_gaugeWithin]
    simp
  rw [potentialWithin_change hx hs hP hf hg, ← e, gaugeWithin_inj]
  exact ⟨fun h => h.potential.symm, fun h => ⟨hf,h.symm⟩⟩

theorem ParallelWithin.logDerivativeWithin (h : P.ParallelWithin A f s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) (hg : P.SmoothFrameWithin 1 g s x) :
    Lie.logDerivativeWithin (f⁻¹ * g) s x = P.potentialWithin g A s x :=
  (parallelW_iff hx hs hP h.smoothFrameWithin hg).mp h

theorem ParallelWithin.mul_const (h : P.ParallelWithin A f s x)
    (hx : x ∈ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularWithin 1 s x) (c : G) :
    P.ParallelWithin A (fun x => f x * c) s x := by
  rw [parallelW_iff hx hs hP (h.smoothFrameWithin.mul (smoothWithin_const (y := c))) h.smoothFrameWithin, h.potential]
  have : (fun x => f x * c)⁻¹ * f = fun _ => c⁻¹ := by
    funext y
    change (f y * c)⁻¹ * f y = _
    group
  rw [this, Lie.logDerivativeWithin, diffWithin_const]

theorem Parallel.mul_const (h : P.Parallel A f s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 1 s) (c : G) :
    P.Parallel A (fun x => f x * c) s :=
  parallel_mk fun x hx => (h.par x hx).mul_const hx hs (hP x hx) c

theorem Parallel.gaugeWithin (h : P.Parallel A f s)
    (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 1 s) (hQ : Q.RegularOn 1 s)
    (hg : P.SmoothBundleMapOn Q 1 g s) :
    Q.Parallel (P.gaugeWithin Q g A s) (fun x => g x * f x) s := by
  refine ⟨hg.act h.smoothFrameOn, fun x hx => ?_⟩
  exact (potentialWithin_gaugeWithin hx hs (hP x hx) (hQ x hx)
    (hg x hx) (h.smoothFrameOn x hx) A).trans (h.potential x hx)

theorem Parallel.push (h : P.Parallel A f s)
    {H : Type*} [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    (ρ : G →G H) (hs : UniqueDiffOnLeaves s) :
    (P.push ρ).Parallel (Connection.push ρ A) (ρ ∘ f) s := by
  refine ⟨h.smoothFrameOn.push ρ, fun x hx => ?_⟩
  rw [potentialWithin_push ρ hx hs (h.smoothFrameOn x hx), Connection.push_apply, h.potential x hx]
  simp

theorem Parallel.pullWithin (h : P.Parallel A f s)
    {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y 1]
    {j : Y → X} {t : Set Y}
    (hs : UniqueDiffOnLeaves s) (ht : UniqueDiffOnLeaves t)
    (hj : SmoothOn 1 j t) (hm : MapsTo j t s) :
    (P.pull j).Parallel (Connection.pullWithin j t A) (f ∘ j) t := by
  refine ⟨h.smoothFrameOn.pull hj hm, fun y hy => ?_⟩
  rw [potentialWithin_pullWithin hy ht hs (hj y hy) hm (h.smoothFrameOn _ (hm hy)),
      Connection.pullWithin_apply, h.potential _ (hm hy)]
  simp

theorem one_parallel_iff (hs : UniqueDiffOnLeaves s) :
    (1 : Bundle X G).Parallel A f s ↔
      SmoothOn 1 f s ∧ EqOn (Lie.logDerivativeWithin f⁻¹ s) A s := by
  have h1 (x : X) : (1 : Bundle X G).SmoothFrameWithin 1 1 s x := smoothFrameWithin_one.mpr smoothWithin_const
  refine ⟨fun h => ⟨fun x hx => smoothFrameWithin_one.mp (h.smoothFrameOn x hx), ?_⟩, ?_⟩
  · intro x hx
    simpa only [mul_one, one_potentialWithin_one] using
      (h.par x hx).logDerivativeWithin hx hs regularWithin_one (h1 x)
  · rintro ⟨hf,he⟩
    refine parallel_mk fun x hx => ?_
    rw [parallelW_iff hx hs regularWithin_one (smoothFrameWithin_one.mpr (hf x hx)) (h1 x),
      one_potentialWithin_one, mul_one]
    exact he hx

theorem Parallel.logDerivativeWithin_inv (h : (1 : Bundle X G).Parallel A f s)
    (hs : UniqueDiffOnLeaves s) :
    EqOn (Lie.logDerivativeWithin f⁻¹ s) A s :=
  ((one_parallel_iff hs).mp h).2

end

section Convex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Bundle V G} {A : Connection V G} {s t : Set V} {f g : V → G} {x y : V}

/-- Uniqueness of parallel frames on convex sets, including a variant
where the equation is tested within a larger domain. -/
theorem parallelW_ratio (hc : Convex ℝ t) (ht : t ⊆ s) (hs : UniqueDiffOnLeaves s)
    (hP : P.RegularOn 1 s)
    (hf : ∀ z ∈ t, P.ParallelWithin A f s z) (hg : ∀ z ∈ t, P.ParallelWithin A g s z)
    (hx : x ∈ t) (hy : y ∈ t) :
    (f x)⁻¹ * g x = (f y)⁻¹ * g y := by
  refine diffWithin_zero_const hc ht hs (f := f⁻¹ * g)
    (fun z hz => (hf z hz).smoothFrameWithin.inv_mul (hg z hz).smoothFrameWithin) ?_ hx hy
  intro z hz
  have eq := (hf z hz).logDerivativeWithin (ht hz) hs (hP _ (ht hz)) (hg z hz).smoothFrameWithin
  rw [(hg z hz).potential] at eq
  exact eq

theorem Parallel.ratio (hf : P.Parallel A f s) (hg : P.Parallel A g s)
    (hc : Convex ℝ s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 1 s) (hx : x ∈ s) (hy : y ∈ s) :
    (f x)⁻¹ * g x = (f y)⁻¹ * g y :=
  parallelW_ratio hc (fun _ h => h) hs hP hf.par hg.par hx hy

end Convex

variable {P : Bundle X G} {A : Connection X G} {γ : ℝ → X} {I : Set ℝ} {f : ℝ → G} {a b : ℝ}

@[simp] theorem parallelTransportAlong_self (P : Bundle X G) (A : Connection X G) (γ : ℝ → X) (a : ℝ) :
    P.parallelTransportAlong A γ a a = 1 := by simp [parallelTransportAlong]

theorem uniqueDiffOnLeaves_seg (h : a ≠ b) : UniqueDiffOnLeaves (uIcc a b) :=
  uniqueDiffOnLeaves_selfModel.mpr (uniqueDiffOn_uIcc h)

/-- Read transport from any horizontal lift. -/
theorem parallelTransportAlong_of_horizontal (hP : (P.pull γ).RegularOn 1 (uIcc a b))
    (hf : P.Horizontal A γ f (uIcc a b)) :
    P.parallelTransportAlong A γ a b = f b * (f a)⁻¹ := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have ex : ∃ z, ∃ g, P.Horizontal A γ g (uIcc a b) ∧ z = g b * (g a)⁻¹ :=
    ⟨_,f,hf,rfl⟩
  let : Nonempty G := ⟨1⟩
  obtain ⟨g,hg,he⟩ := Classical.epsilon_spec ex
  rw [parallelTransportAlong, ite_eq_right hab, he]
  have h := Parallel.ratio hf hg (convex_uIcc ..) (uniqueDiffOnLeaves_seg hab) hP
    left_mem_uIcc right_mem_uIcc
  calc
    _ = f b * ((f b)⁻¹ * g b) * (g a)⁻¹ := by group
    _ = _ := by rw [← h]; group

theorem parallelTransportAlong_congr_horizontal
    {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Bundle Y G} {B : Connection Y G} {δ : ℝ → Y}
    (h : ∀ f, P.Horizontal A γ f (uIcc a b) ↔ Q.Horizontal B δ f (uIcc a b)) :
    P.parallelTransportAlong A γ a b = Q.parallelTransportAlong B δ a b := by
  simp only [parallelTransportAlong, h]

private theorem parallel_change
    {P Q : Bundle ℝ G} {A B : Connection ℝ G}
    (hf : P.Parallel A f I)
    (he : ∀ x ∈ I, EqOn (Q.frame x) (P.frame x) I) (ha : EqOn B A I) :
    Q.Parallel B f I := by
  refine parallel_mk fun x hx => ?_
  have e : (Q.frame x)⁻¹ * f =ᶠ[𝓝[I] x] (P.frame x)⁻¹ * f :=
    eventually_mem_nhdsWithin.mono fun y hy => by
      change (Q.frame x y)⁻¹ * f y = (P.frame x y)⁻¹ * f y
      rw [he x hx hy]
  refine ⟨SmoothWithin.congr_of_eventuallyEq (hf.smoothFrameOn x hx) e (e.self_of_nhdsWithin hx), ?_⟩
  rw [potentialWithin_apply, ha hx, Lie.logDerivativeWithin, diffWithin_congr hx e, ← potentialWithin_apply]
  exact hf.potential x hx

theorem parallelTransportAlong_congr_aux
    {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Bundle Y G} {B : Connection Y G} {δ : ℝ → Y}
    (he : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, P.frame (γ x) (γ y) = Q.frame (δ x) (δ y))
    (ha : EqOn (Connection.pullWithin γ (uIcc a b) A) (Connection.pullWithin δ (uIcc a b) B) (uIcc a b)) :
    P.parallelTransportAlong A γ a b = Q.parallelTransportAlong B δ a b :=
  parallelTransportAlong_congr_horizontal fun _ =>
    ⟨fun h => parallel_change h (fun x hx y hy => (he x hx y hy).symm) ha.symm,
      fun h => parallel_change h (fun x hx y hy => he x hx y hy) ha⟩

variable [RegularModel X 1]

omit [RegularModel X 1] in
theorem parallelTransportAlong_congr {B : Connection X G} {δ : ℝ → X}
    (he : EqOn γ δ (uIcc a b)) (ha : ∀ t ∈ uIcc a b, A (γ t) = B (γ t)) :
    P.parallelTransportAlong A γ a b = P.parallelTransportAlong B δ a b := by
  refine parallelTransportAlong_congr_aux (fun x hx y hy => by rw [he hx, he hy]) ?_
  intro x hx
  rw [Connection.pullWithin_apply, Connection.pullWithin_apply, ha x hx, he hx, diffWithin_congr_on hx he]

theorem parallelTransportAlong_pullWithin
    {Y F : Type*} [TopologicalSpace Y] [Space Y] [Model Y F]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel Y 1]
    {s : Set Y} {j : Y → X} {δ : ℝ → Y}
    (hs : UniqueDiffOnLeaves s) (hj : SmoothOn 1 j s)
    (hδ : SmoothOn 1 δ (uIcc a b)) (hm : MapsTo δ (uIcc a b) s) :
    (P.pull j).parallelTransportAlong (Connection.pullWithin j s A) δ a b = P.parallelTransportAlong A (j ∘ δ) a b := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  exact parallelTransportAlong_congr_aux (fun _ _ _ _ => rfl) fun _ hx =>
    (Connection.pullWithin_comp hx (uniqueDiffOnLeaves_seg hab) hs (hj _ (hm hx)) (hδ _ hx) hm A).symm

theorem Horizontal.comp
    (hf : P.Horizontal A γ f I) (hI : UniqueDiffOnLeaves I) (hγ : SmoothOn 1 γ I)
    {J : Set ℝ} {r : ℝ → ℝ} (hJ : UniqueDiffOnLeaves J) (hr : SmoothOn 1 r J) (hm : MapsTo r J I) :
    P.Horizontal A (γ ∘ r) (f ∘ r) J :=
  (Parallel.pullWithin hf hI hJ hr hm).congr (fun _ _ => rfl) fun _ hx =>
    Connection.pullWithin_comp hx hJ hI (hγ _ (hm hx)) (hr _ hx) hm A

theorem Horizontal.mono
    (hf : P.Horizontal A γ f I) (hI : UniqueDiffOnLeaves I) (hγ : SmoothOn 1 γ I)
    {J : Set ℝ} (hJ : UniqueDiffOnLeaves J) (h : J ⊆ I) :
    P.Horizontal A γ f J :=
  Horizontal.comp (r := id) hf hI hγ hJ smoothOn_id h

end Yamabe.Manifolds.Bundle

end

end

end OAI
