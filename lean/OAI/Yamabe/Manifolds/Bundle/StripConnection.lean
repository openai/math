module
public import OAI.Yamabe.Manifolds.Bundle.RadialGauge
public import OAI.Yamabe.Manifolds.Bundle.TemporalGauge

namespace OAI

/-!
# The derivative of a connection in PT gauge

Over a strip of paths parametrized by T, PT from time a to time t
identifies the endpoint pullback bundles. In this temporal gauge,
the time derivative of the slice connection is F_{t,space}.
-/

public section

noncomputable section
set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds.Bundle

open Function

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

variable [RegularModel X 3]
  {T F : Type*} [TopologicalSpace T] [Space T] [Model T F]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [RegularModel T 2]
  {P : Bundle X G} {A : Connection X G} {γ : T → ℝ → X}
  {s : Set X} {S : Set T} {I : Set ℝ} {x : T} {a t : ℝ}

omit [RegularModel T 2] in
theorem potentialWithin_gaugeWithin_at {P Q : Bundle T G} (h : Q.frame x x = 1) (u : T → G)
    (A : Connection T G) (S : Set T) :
    P.potentialWithin (u * Q.frame x) A S x = P.gaugeWithin Q u⁻¹ A S x := by
  simp only [potentialWithin_apply, gaugeWithin, Pi.mul_apply, Pi.inv_apply, h, mul_one, inv_inv, mul_assoc]

@[expose] public section

/-- At slice t, the pulled connection transported back to slice a. -/
def sliceParallelTransport (P : Bundle X G) (A : Connection X G) (γ : T → ℝ → X) (S : Set T)
    (a t : ℝ) :
    Connection T G :=
  (P.pull (fun x => γ x t)).gaugeWithin (P.pull (fun x => γ x a))
    (fun x => P.parallelTransportAlong A (γ x) a t)⁻¹
    (Connection.pullWithin (fun x => γ x t) S A) S

/-- Integrand in the PT variation formula. -/
def forcedTransport (P : Bundle X G) (A : Connection X G) (s : Set X) (γ : T → ℝ → X) (S : Set T)
    (I : Set ℝ) (a : ℝ) (x : T) (v : F) (t : ℝ) : Lie G :=
  let D := diffWithin (uncurry γ) (S ×ˢ I) (x,t)
  (Lie.Ad G (P.parallelTransportAlong A (γ x) a t)).symm
    (P.curvatureWithin A s (γ x t) ![D (0,1), D (v,0)])

end

omit [RegularModel X 3] [RegularModel T 2] in
@[simp]
theorem sliceParallelTransport_self : P.sliceParallelTransport A γ S a a = Connection.pullWithin
    (fun x => γ x a) S A := by
  unfold sliceParallelTransport
  rw [show (fun x => P.parallelTransportAlong A (γ x) a a) = 1 from funext fun x => parallelTransportAlong_self ..,
    inv_one, gaugeWithin_one]

private def refFrame (P : Bundle X G) (A : Connection X G) (γ : T → ℝ → X)
    (x : T) (a : ℝ) (z : T × ℝ) :=
  P.parallelTransportAlong A (γ z.1) a z.2 * P.frame (γ x a) (γ z.1 a)

local notation "Q" => P.pull (uncurry γ)
local notation "D" => SProd.sprod S I
local notation "B" => Connection.pullWithin (uncurry γ) (D) A
local notation "f" => refFrame P A γ x a
local notation "b" => potentialWithin Q f B D

omit [RegularModel T 2] in
private theorem smoothFrameWithin_ref
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ I)) (hm : MapsTo (uncurry γ) (S ×ˢ I) s)
    (_hS : UniqueDiffOnLeaves S) (hc : Convex ℝ I) (_hI : UniqueDiffOnLeaves I) (ha : a ∈ I)
    (hx : x ∈ S) (ht : t ∈ I) :
    (Q).SmoothFrameWithin 2 (f) (D) (x,t) := by
  have : RegularModel X (2+1) := inferInstanceAs (RegularModel X 3)
  have h : (P.pull (fun z : T × ℝ => γ z.1 a)).SmoothBundleMapOn (Q) 2
      (fun z => P.parallelTransportAlong A (γ z.1) a z.2) (D) :=
    hA.smoothBundleMapOn_parallelTransportAlong_var (S := D) (I := I) (γ := fun z => γ z.1) hs hP
      (hγ.comp (smoothOn_fst.fst.prodMk smoothOn_snd) (fun _ h => ⟨h.1.1,h.2⟩))
      (fun z h => @hm (z.1.1,z.2) ⟨h.1.1,h.2⟩)
      hc smoothOn_const smoothOn_snd (fun _ _ => ha) (fun _ h => h.2)
  exact (h (x,t) ⟨hx,ht⟩).act smoothFrameWithin_frame

private theorem potential_comp {Y J : Type*} [TopologicalSpace Y] [Space Y] [Model Y J]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [RegularModel Y 1]
    {i : Y → T × ℝ} {y : Y} {s' : Set Y}
    (hγ : SmoothOn 3 (uncurry γ) D) (hD : UniqueDiffOnLeaves D) (hy : y ∈ s') (hs : UniqueDiffOnLeaves s')
    (hi : SmoothWithin 1 i s' y) (hm : MapsTo i s' D) (hf : (Q).SmoothFrameWithin 1 f D (i y)) :
    (P.pull (uncurry γ ∘ i)).potentialWithin (f ∘ i) (Connection.pullWithin (uncurry γ ∘ i) s' A) s' y =
      b (i y) ∘L diffWithin i s' y := by
  rw [potentialWithin_congr_right (Connection.pullWithin_comp hy hs hD
      ((hγ _ (hm hy)).of_le (by decide)) hi hm A)]
  exact potentialWithin_pullWithin hy hs hD hi hm hf B

private theorem temporal_coeff
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ I)) (hm : MapsTo (uncurry γ) (S ×ˢ I) s)
    (hS : UniqueDiffOnLeaves S) (hc : Convex ℝ I) (hI : UniqueDiffOnLeaves I) (ha : a ∈ I)
    (hx : x ∈ S) (ht : t ∈ I) :
    ∀ᶠ z in 𝓝[D] (x,t), b z (0,1) = 0 := by
  have hf := (smoothFrameWithin_ref hA hs hP hγ hm hS hc hI ha hx ht).of_le (show 1 ≤ 2 by decide)
  have hQ := ((hP.pull hγ hm) (x,t) ⟨hx,ht⟩).of_le (show 1 ≤ 3 by decide)
  filter_upwards [hf.eventually hQ, self_mem_nhdsWithin]
  rintro ⟨y,r⟩ hfr ⟨hy,hr⟩
  have hi : SmoothOn 1 (Prod.mk y) I := smoothOn_const.prodMk smoothOn_id
  have him : MapsTo (Prod.mk y) I D := fun _ h => ⟨hy,h⟩
  have hj : P.AdmissiblePath A (uncurry γ ∘ Prod.mk y) I :=
    hA.admissiblePath hs (hP.of_le (by decide)) ((hγ.of_le (by decide)).comp hi him) (hm.comp him)
  have hp : P.Horizontal A (uncurry γ ∘ Prod.mk y) (f ∘ Prod.mk y) I :=
    Parallel.mul_const (hj.horizontal hc hI ha) hI hj.regular (P.frame (γ x a) (γ y a))
  have e := Parallel.potential hp r hr
  rw [potential_comp hγ (hS.prod hI) hr hI (hi _ hr) him hfr, diffWithin_inr hr hI] at e
  exact DFunLike.congr_fun e 1

private theorem spatial_coeff
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ I)) (hm : MapsTo (uncurry γ) (S ×ˢ I) s)
    (hS : UniqueDiffOnLeaves S) (hc : Convex ℝ I) (hI : UniqueDiffOnLeaves I) (ha : a ∈ I)
    (hx : x ∈ S) (ht : t ∈ I) (v : F) :
    P.sliceParallelTransport A γ S a t x v = b (x,t) (v,0) := by
  have hf := smoothFrameWithin_ref hA hs hP hγ hm hS hc hI ha hx ht
  have h0 : let R := P.pull (fun y => γ y a); R.frame x x = 1 :=
    (hP _ (@hm (x,a) ⟨hx,ha⟩)).self
  unfold sliceParallelTransport
  rw [← potentialWithin_gaugeWithin_at h0]
  have hi : SmoothWithin 1 (fun y => (y,t)) S x := smoothWithin_id.prodMk smoothWithin_const
  have e := potential_comp hγ (hS.prod hI) hx hS hi (fun _ h => ⟨h,ht⟩) (hf.of_le (by decide))
  rw [diffWithin_inl hx hS] at e
  exact DFunLike.congr_fun e v

/-- In PT gauge, the connection on each slice differentiates in time
to the temporal-spatial curvature. -/
theorem SmoothConnectionOn.sliceParallelTransport_deriv
    (hA : P.SmoothConnectionOn 2 A s) (hs : UniqueDiffOnLeaves s) (hP : P.RegularOn 3 s)
    (hγ : SmoothOn 3 (uncurry γ) (S ×ˢ I)) (hm : MapsTo (uncurry γ) (S ×ˢ I) s)
    (hS : UniqueDiffOnLeaves S) (hc : Convex ℝ I) (hI : UniqueDiffOnLeaves I) (ha : a ∈ I)
    (hx : x ∈ S) (ht : t ∈ I) (v : F) :
    SmoothWithin 1 (fun t => P.sliceParallelTransport A γ S a t x v) I t ∧
    HasDerivWithinAt (fun t => P.sliceParallelTransport A γ S a t x v)
      (P.forcedTransport A s γ S I a x v t) I t := by
  have : RegularModel X (1+1) := inferInstanceAs (RegularModel X 2)
  have : RegularModel (T × ℝ) (1+1) := inferInstanceAs (RegularModel (T × ℝ) 2)
  have hz : (x,t) ∈ D := ⟨hx,ht⟩
  have hD := hS.prod hI
  have hf := smoothFrameWithin_ref hA hs hP hγ hm hS hc hI ha hx ht
  have hzP := (hP _ (hm hz)).of_le (show 2 ≤ 3 by decide)
  have hzQ := (hP.pull hγ hm _ hz).of_le (show 2 ≤ 3 by decide)
  have hzA := (hA _ (hm hz)).of_le (show 1 ≤ 2 by decide)
  have hzγ := (hγ _ hz).of_le (show 2 ≤ 3 by decide)
  have hzB := hzA.pullWithin hz hD hs hzγ hm (hzP.of_le (by decide))
  obtain ⟨hb, hd⟩ := temporal hx ht hS hI (hzB.potentialWithin hz hD hzQ hf)
    (temporal_coeff hA hs hP hγ hm hS hc hI ha hx ht) v
  rw [curvatureWithin_potentialWithin hz hD hzQ hzB hf, curvatureWithin_pullWithin hz hD hs hzγ hm hzP hzA] at hd
  have he (t) (ht : t ∈ I) := spatial_coeff hA hs hP hγ hm hS hc hI ha hx ht v
  refine ⟨hb.congr he (he _ ht), ?_⟩
  have hfx : f (x,t) = P.parallelTransportAlong A (γ x) a t := by
    have hr : P.frame (γ x a) (γ x a) = 1 := (hP _ (@hm (x,a) ⟨hx,ha⟩)).self
    simp [refFrame, hr]
  rw [hfx] at hd
  let L := diffWithin (uncurry γ) D (x,t)
  have hv : ![L (0,1), L (v,0)] = L ∘ ![(0,1), (v,0)] := by funext i; fin_cases i <;> rfl
  simp only [forcedTransport]
  rw [hv]
  exact hd.congr he (he _ ht)

end Yamabe.Manifolds.Bundle

end

end

end OAI
