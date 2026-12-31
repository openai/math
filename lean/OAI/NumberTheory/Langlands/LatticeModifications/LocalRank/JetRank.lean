module

public import OAI.NumberTheory.Langlands.PressureBook
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay
public import Mathlib.Analysis.Convex.Deriv

/-!
# The numeric jet ranks K and their window interpretation

Depths include an optional starting depth to buffer a crossing.
K is in the unpinned convention. `JetLaw` tests on **every**
finite window, including by joined prescriptions on finitely
many boxes. It also gives ranks independently of starting
depth (after paying for crossings).

This file includes the calculus reducing that to:
* upper cost bound
* asymptotic cofinality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
open Filter PressureRoots
open scoped Topology

def velocity (p : ℝ → ℝ) (h : ℝ) : ℝ :=
  derivWithin p (Set.Iio h) h

def secant (p : ℝ → ℝ) (h w : ℝ) : ℝ :=
  (p h - p (h-w))/w

section
variable {p : ℝ → ℝ} (hp : ConvexOn ℝ Set.univ p) {x y w : ℝ}

lemma secant_eq : secant p x w = slope p (x-w) x := by
  simp [secant, slope_def_field]

include hp

lemma secant_le (hw : 0 < w) : secant p x w ≤ velocity p x := by
  rw [secant_eq]
  exact hp.slope_le_leftDeriv_of_mem_interior (Set.mem_univ _) (by simp) (sub_lt_self _ hw)

lemma velocity_before (hw : 0 < w) (hy : y ≤ x - w) : velocity p y ≤ secant p x w := by
  rw [secant_eq]
  exact (hp.monotoneOn_leftDeriv (by simp) (by simp) hy).trans
    ((hp.leftDeriv_le_rightDeriv_of_mem_interior (by simp)).trans
      (hp.rightDeriv_le_slope_of_mem_interior (by simp) trivial (sub_lt_self _ hw)))

lemma exists_secant_gt {c : ℝ} (h : c < velocity p x) : ∃ w > 0, c < secant p x w := by
  rw [velocity, hp.leftDeriv_eq_sSup_slope_of_mem_interior (by simp)] at h
  obtain ⟨_,⟨y,hy,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (by
    simp; exact exists_lt x) h
  exact ⟨x-y, by simpa using hy, by simpa [secant_eq, slope_comm _ y x] using ht⟩

lemma velocity_le {c : ℝ} (h : ∀ w > 0, secant p x w ≤ c) : velocity p x ≤ c := by
  by_contra! he
  obtain ⟨w,hw,hs⟩ := exists_secant_gt hp he
  exact hs.not_ge (h w hw)
end

-- Keep P polymorphic in sites for cap reduction
def capRate {σ : Type*} (P : (σ → ℝ) → ℝ) (f : σ → ℝ) (w : ℝ) : ℝ :=
  (P f - P (fun x => f x - w))/w

def Cheap {I} (U : UFrame I) {X : I → Type}
    (c : (Σ i, X i) → ℝ) : Prop :=
  ∃ b, ∀ᶠ x in U.sites X, c x ≤ b

section
variable {I} {U : UFrame I} {X : I → Type} {c : (Σ i, X i) → ℝ}

lemma cheap_const (a : ℝ) : Cheap U (fun _ : Σ i, X i => a) :=
  ⟨_, .of_forall (fun _ => le_rfl)⟩

lemma Cheap.sub (h : Cheap U c) (w : ℝ) : Cheap U (fun x => c x - w) := by
  obtain ⟨b,h⟩ := h
  exact ⟨_, h.mono (fun _ hx => sub_le_sub_right hx w)⟩
end

/-- Through-site data for a family of boxes.
Start convention set by the depth buffer needed at crossings,
and 0 works for ordinary families. -/
structure Ray {I : Type} (X : I → Type) where
  domain (t : ℝ) (pin : Bool) (i : I) : Set (X i)
  unpin (t pin i) : domain t pin i ⊆ domain t false i
  Start : ℝ → Prop
  nonneg {s} : Start s → 0 ≤ s
  simplex : ℝ → ℝ
  continuous : ContinuousOn simplex (Set.Ioi 0)

namespace Ray

variable {I : Type} {X : I → Type} {b : Ray X} {U : UFrame I}

def Bid (b : Ray X) (U : UFrame I) (start j : ℝ)
    (times : Finset ℝ) (price : (Σ i, X i) → ℝ) : Prop :=
  ∀ᶠ x in U.sites X, 0 < price x →
    ∃ t ∈ times, x.2 ∈ b.domain (start+t) false x.1 ∧ price x ≤ t*j

lemma Bid.top {start j : ℝ} {times : Finset ℝ} {price}
    (h : b.Bid U start j times price) :
    ∃ c, ∀ᶠ x in U.sites X, price x ≤ c := by
  obtain ⟨c,hc⟩ := (times.image (· * j)).bddAbove
  refine ⟨max c 0, ?_⟩
  filter_upwards [h] with x hx
  rcases le_or_gt (price x) 0 with h | h
  · exact h.trans (le_max_right ..)
  obtain ⟨t,ht,-,hle⟩ := hx h
  exact hle.trans ((hc (Finset.mem_image_of_mem _ ht)).trans (le_max_left ..))

variable (b U) (P : Price X → ℝ)

def offer (t : ℝ) (pin : Bool) (h : ℝ) : Price X :=
  {x | x.2 ∈ b.domain t pin x.1}.indicator (fun _ => h)

/-- Pressure curve of the box at depth parameter t. -/
def curve (t : ℝ) (pin : Bool) (h : ℝ) : ℝ := P (b.offer t pin h)

/-- At a fixed box, the displacement rank at offer h. -/
def displacement (t : ℝ) (pin : Bool) (h : ℝ) : ℝ :=
  velocity (b.curve P t pin) h

structure Curved : Prop where
  convex (t pin) : ConvexOn ℝ Set.univ (b.curve P t pin)
  cap (t pin h) {w} : 0 < w →
    secant (b.curve P t pin) h w = capRate P (b.offer t pin h) w

def slopes (s j : ℝ) : Set ℝ :=
  (fun t => b.displacement P (s+t) false (t*j)) '' Set.Ioi 0

def jetRank (j : ℝ) : ℝ :=
  sSup (⋃ s, ⋃ (_ : b.Start s), b.slopes P s j)

def Within (s j : ℝ) (f : Price X) : Prop :=
  ∃ times : Finset ℝ, (∀ t ∈ times, 0 < t) ∧ b.Bid U s j times f

structure RayAt (j K : ℝ) : Prop where
  upper : K ≤ b.simplex j
  rank {s} : b.Start s → IsLUB (b.slopes P s j) K
  caps {s} : b.Start s → ∀ {f}, b.Within U s j f → ∀ w > 0, capRate P f w ≤ K
  limit {s} : b.Start s → ∀ w > 0, Tendsto
    (fun t => secant (b.curve P (s+t) false) (t*j) w) atTop (𝓝 K)

structure JetLaw : Prop extends b.Curved P where
  at_rank {j} : 0 < j → b.RayAt U P j (b.jetRank P j)

structure Evidence (j : ℝ) : Prop extends b.Curved P where
  bound {s} : b.Start s → ∀ {f}, b.Within U s j f →
    ∀ w > 0, capRate P f w ≤ b.simplex j
  later {s} : b.Start s → ∀ {f}, b.Within U s j f →
    ∀ w > 0, ∀ a < capRate P f w, ∀ c : ℝ,
      ∀ᶠ t in atTop, a < secant (b.curve P (s+t) false) (t*j - c) w

variable {b U P} {j s t : ℝ}

lemma Within.cheap {f} (h : b.Within U s j f) : Cheap U f := by
  obtain ⟨_,_,h⟩ := h
  exact h.top

lemma Within.max {f g} (h : b.Within U s j f) (k : b.Within U s j g) :
    b.Within U s j (fun x => max (f x) (g x)) := by
  obtain ⟨T,hT,h⟩ := h
  obtain ⟨T',hT',k⟩ := k
  refine ⟨T ∪ T',fun t ht => (Finset.mem_union.mp ht).elim (hT t) (hT' t),?_⟩
  filter_upwards [h,k] with x h k
  rcases le_total (g x) (f x) with p | p
  · rw [_root_.max_eq_left p]
    intro hp
    obtain ⟨t,ht,h⟩ := h hp
    exact ⟨t,Finset.mem_union_left _ ht,h⟩
  rw [_root_.max_eq_right p]
  intro hp
  obtain ⟨t,ht,h⟩ := k hp
  exact ⟨t,Finset.mem_union_right _ ht,h⟩

lemma within_offer (ht : 0 < t) (pin : Bool) :
    b.Within U s j (b.offer (s+t) pin (t*j)) := by
  refine ⟨{t}, by simp [ht], .of_forall fun x => ?_⟩
  by_cases hx : x.2 ∈ b.domain (s+t) pin x.1
  · simp [offer,hx,b.unpin _ pin x.1 hx]
  · simp [offer,hx]

lemma Evidence.rayAt (h : b.Evidence U P j) (hn : ∃ s, b.Start s) :
    b.RayAt U P j (b.jetRank P j) := by
  let T := ⋃ s, ⋃ (_ : b.Start s), b.slopes P s j
  have hn : T.Nonempty := by
    obtain ⟨s,hs⟩ := hn
    exact ⟨_,Set.mem_iUnion₂.mpr ⟨s,hs,1,by simp,rfl⟩⟩
  have hb : b.simplex j ∈ upperBounds T := by
    intro a ha
    obtain ⟨s,hs,t,ht,rfl⟩ := Set.mem_iUnion₂.mp ha
    refine velocity_le (h.convex ..) (fun w hw => ?_)
    rw [h.cap _ _ _ hw]
    exact h.bound hs (within_offer ht _) w hw
  have lub := isLUB_csSup hn ⟨_,hb⟩
  have sec_le {s t} (hs : b.Start s) (ht : 0 < t) {w} (hw : 0 < w) :
      secant (b.curve P (s+t) false) (t*j) w ≤ sSup T :=
    (secant_le (h.convex ..) hw).trans (lub.1 (Set.mem_iUnion₂.mpr ⟨s,hs,t,ht,rfl⟩))
  have grows (s : ℝ) {W} (hW : 0 < W) {a} (ha : a < sSup T) :
      ∀ᶠ t in atTop, a < secant (b.curve P (s+t) false) (t*j) W := by
    obtain ⟨_,hm,ha⟩ := exists_lt_of_lt_csSup hn ha
    obtain ⟨d,hd,u,hu,rfl⟩ := Set.mem_iUnion₂.mp hm
    obtain ⟨w,hw,ha⟩ := exists_secant_gt (h.convex ..) ha
    rw [h.cap _ _ _ hw] at ha
    filter_upwards [(tendsto_atTop_add_const_right _ (s-d) tendsto_id).eventually
      (h.later hd (within_offer hu false) w hw a ha (W+(s-d)*j))] with t ht
    rw [id_eq, show d+(t+(s-d)) = s+t by ring] at ht
    exact ht.trans_le ((secant_le (h.convex ..) hw).trans
      (velocity_before (h.convex ..) hW (by linarith)))
  refine ⟨lub.2 hb, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨fun _ ha => lub.1 (Set.mem_iUnion₂.mpr ⟨s,hs,ha⟩), ?_⟩
    intro a ha
    by_contra! he
    obtain ⟨t,ht,hgt⟩ := ((eventually_gt_atTop 0).and (grows s zero_lt_one he)).exists
    exact hgt.not_ge ((secant_le (h.convex ..) zero_lt_one).trans (ha ⟨t,ht,rfl⟩))
  · intro s hs f hf w hw
    by_contra! he
    obtain ⟨t,ht,hgt⟩ := ((eventually_gt_atTop 0).and (h.later hs hf w hw _ he 0)).exists
    rw [sub_zero] at hgt
    exact hgt.not_ge (sec_le hs ht hw)
  · intro s hs w hw
    refine tendsto_order.2 ⟨fun _ => grows s hw, fun a ha => ?_⟩
    filter_upwards [eventually_gt_atTop 0] with _ ht
    exact (sec_le hs ht hw).trans_lt ha

lemma JetLaw.hasDeriv (h : b.JetLaw U P) (t pin x) :
    HasDerivWithinAt (b.curve P t pin) (b.displacement P t pin x) (Set.Iio x) x :=
  (h.convex ..).hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)

lemma JetLaw.displacement_le (h : b.JetLaw U P)
    (hs : b.Start s) (ht : 0 < t) (hj : 0 < j) (pin) :
    b.displacement P (s+t) pin (t*j) ≤ b.jetRank P j := by
  refine velocity_le (h.convex ..) (fun w hw => ?_)
  rw [h.cap _ _ _ hw]
  exact (h.at_rank hj).caps hs (within_offer ht _) w hw

lemma JetLaw.simplex_bound (h : b.JetLaw U P)
    (hs : b.Start s) (ht : 0 < t) (hj : 0 < j) (pin) :
    b.displacement P (s+t) pin (t*j) ≤ b.simplex j :=
  (h.displacement_le hs ht hj pin).trans (h.at_rank hj).upper

/-! ### Consequences of the lower estimate -/

/-- At every absolute depth `t`, a lower bound for all positive
orders up to (not including) `J`. -/
def Initial (b : Ray X) (P : Price X → ℝ) (J : ℝ) : Prop :=
  ∀ {t}, 0 < t → ∀ pin, ∀ {j}, 0 < j → j < J →
    b.simplex j ≤ b.displacement P t pin (t*j)

lemma JetLaw.bound_absolute (upper : b.JetLaw U P) (hs : b.Start s) (ht : s < t)
    (pin) (hj : 0 < j) :
    b.displacement P t pin (t*j) ≤ b.simplex ((t/(t-s))*j) := by
  have ht' := sub_pos.mpr ht
  have ht0 := (b.nonneg hs).trans_lt ht
  simpa only [add_sub_cancel, ← mul_assoc, mul_div_cancel₀ _ ht'.ne'] using
    upper.simplex_bound hs ht' (show 0 < (t/(t-s))*j by positivity) pin

lemma exists_smaller {c : ℝ} (hj : 0 < j) (hc : c < b.simplex j) :
    ∃ j' ∈ Set.Ioo 0 j, c < b.simplex j' := by
  have h := b.continuous
  have hi : ∀ᶠ x in 𝓝[<] j, x ∈ Set.Ioo 0 j := Ioo_mem_nhdsLT hj
  exact (hi.and (((h.continuousAt (Ioi_mem_nhds hj)).continuousWithinAt).eventually
    (lt_mem_nhds hc))).exists

namespace Initial
variable {J : ℝ} (lower : b.Initial P J) (upper : b.JetLaw U P)
include lower upper

lemma ordinary_eq (ho : b.Start 0) (ht : 0 < t)
    (pin) (hj : 0 < j) (hj' : j < J) :
    b.displacement P t pin (t*j) = b.simplex j := by
  refine le_antisymm ?_ (lower ht pin hj hj')
  simpa using upper.simplex_bound ho ht hj pin

lemma absolute_limit (hs : b.Start s) (pin) (hj : 0 < j) (hj' : j < J) :
    Tendsto (fun t => b.displacement P t pin (t*j)) atTop (𝓝 (b.simplex j)) := by
  have hsub : Tendsto (· - s) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-s) tendsto_id
  have h : Tendsto (fun t => t/(t-s)*j) atTop (𝓝 j) := by
    have : Tendsto (fun t => (1+s/(t-s))*j) atTop (𝓝 j) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add (tendsto_const_nhds.div_atTop
        (a := s) hsub)).mul_const j
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    field_simp [(sub_pos.mpr ht).ne']
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((b.continuous.continuousAt (Ioi_mem_nhds hj)).tendsto.comp h)
    ((eventually_gt_atTop 0).mono fun _ ht => lower ht pin hj hj')
    ((eventually_gt_atTop s).mono fun _ ht => upper.bound_absolute hs ht pin hj)

lemma limit (hs : b.Start s) (pin) (hj : 0 < j) (hj' : j < J) {w} (hw : 0 < w) :
    Tendsto (fun t => secant (b.curve P (s+t) pin) (t*j) w) atTop (𝓝 (b.simplex j)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨u,hu,ha'⟩ := exists_smaller hj ha
    filter_upwards [eventually_gt_atTop (-s), eventually_ge_atTop ((w+s*u)/(j-u))]
      with t ht ht'
    refine ha'.trans_le ((lower (t := s+t) (by linarith) pin hu.1 (hu.2.trans hj')).trans
      (velocity_before (upper.convex ..) hw ?_))
    linarith [(div_le_iff₀ (sub_pos.mpr hu.2)).mp ht']
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact lt_of_le_of_lt ((secant_le (upper.convex ..) hw).trans
      (upper.simplex_bound hs ht hj pin)) ha

lemma jetRank_eq (hs : b.Start s) (hj : 0 < j) (hj' : j < J) :
    b.jetRank P j = b.simplex j :=
  tendsto_nhds_unique ((upper.at_rank hj).limit hs _ zero_lt_one)
    (lower.limit upper hs false hj hj' zero_lt_one)

end Initial
/-! ### Exact comparison, with price slack -/

lemma Bid.slack {times : Finset ℝ} {f : Price X}
    (hf : b.Bid U s j times f) {ε : ℝ} (he : 0 < ε) (pos : 0 < j) :
    ∃ j' ∈ Set.Ioo 0 j, b.Bid U s j' times (fun x => f x - ε) := by
  have h : ∀ᶠ j' in 𝓝[<] j, ∀ t ∈ times, t*j-ε ≤ t*j' :=
    (eventually_all_finset _).mpr fun t _ =>
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.mul tendsto_id)).eventually
        (le_mem_nhds (sub_lt_self (t*j) he))
  obtain ⟨j', hj', hj⟩ := (h.and (Ioo_mem_nhdsLT pos)).exists
  refine ⟨j', hj, ?_⟩
  filter_upwards [hf] with x hx h
  obtain ⟨t,ht,hx,w⟩ := hx (he.trans (sub_pos.mp h))
  exact ⟨t,ht,hx,(sub_le_sub w le_rfl).trans (hj' _ ht)⟩

end Ray
end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
