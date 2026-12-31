module

public import Mathlib.Topology.MetricSpace.Defs
public import OAI.NumberTheory.Langlands.CenterDefs
public import OAI.NumberTheory.Langlands.ConeDefs
public import OAI.NumberTheory.Langlands.UltraLimit

import Mathlib.Topology.Algebra.Ring.Real
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.ConeSum
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Flat sets

Used for the embedding criterion via reading subspaces.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

variable {X : Type*} [MetricSpace X] [Zero X]

structure Plain (s : Set X) : Prop extends IsGeoCone s where
  pair_add : ∀ ⦃x y z : X⦄, x ∈ s → y ∈ s → z ∈ s →
    pairing (coneAdd x y) z = pairing x z + pairing y z

variable [CAT0Cone X] {s : Set X}

lemma Plain.dist_add (h : Plain s) {x y z} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    dist (coneAdd x z) (coneAdd y z) = dist x y :=
  (FlatTriangle.of_pairing_coneAdd (h.pair_add hx hy hz)).dist_coneAdd

lemma Plain.sum (h : Plain s)
    {I : Type*} {t : Finset I} {w : I → ℝ} {p : I → X}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i ∈ t, p i ∈ s) :
    IsConeWeightedSum t w p (coneWeightedSum t w p) ∧
    coneWeightedSum t w p ∈ s ∧
    ∀ z ∈ s, pairing (coneWeightedSum t w p) z = ∑ i ∈ t, w i * pairing (p i) z := by
  classical
  induction t using Finset.induction with
  | empty =>
    have e : IsConeWeightedSum ∅ w p 0 := ⟨by simp, by simp, by simp⟩
    rw [← e.eq_sum]
    exact ⟨e, h.zero_mem, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨hb, hq, he⟩ := ih (fun j hj ↦ hp _ (Finset.mem_insert_of_mem hj))
    let x := dilate (w i) (p i)
    let y := coneAdd x (coneWeightedSum t w p)
    have hx := h.dilate_mem (w i) (hp i (Finset.mem_insert_self ..))
    have hy : y ∈ s := h.add_mem hx hq
    have ep (z) (hz : z ∈ s) :
        pairing y z = ∑ j ∈ insert i t, w j * pairing (p j) z := by
      rw [Finset.sum_insert hi, ← he z hz]
      exact (h.pair_add hx hq hz).trans (by rw [pairing_dilate _ _ (hw i)])
    have e : IsConeWeightedSum (insert i t) w p y := by
      refine ⟨fun j _ ↦ hw j, fun z ↦ ?_, (ep y hy).symm⟩
      rw [Finset.sum_insert hi, ← pairing_dilate _ _ (hw i)]
      exact (add_le_add le_rfl (hb.pairing_le z)).trans (pairing_coneAdd_ge ..)
    rw [← e.eq_sum]
    exact ⟨e, hy, ep⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin

/-!
# Translations of cone limits

Translate stagewise, by vectors with no assumption on their norm.
One obtains a contraction into a pointed ultralimit; this contraction
is isometric within sets made of compatible Euclidean pieces. We use
one such contraction, regardless of layout, to neutralize unknown digits
in orbit circumcenter arguments.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open _root_.Filter Topology UltraLimit

structure Bass {τ : Type*} (U : Ultrafilter τ)
    (A : τ → Type*) [∀ i, MetricSpace (A i)] [∀ i, Zero (A i)]
    (X : Type*) [MetricSpace X] [Zero X] where
  rep : (∀ i, A i) → X → Prop
  exists_rep : ∀ x, ∃ a, rep a x
  dist_rep : ∀ {a b x y}, rep a x → rep b y →
    Tendsto (fun i ↦ dist (a i) (b i)) U (𝓝 (dist x y))
  zero : rep 0 0
  add : ∀ {a b x y}, rep a x → rep b y →
    rep (fun i ↦ coneAdd (a i) (b i)) (coneAdd x y)
  smul : ∀ {a x}, rep a x → ∀ t : ℝ, rep (fun i ↦ dilate t (a i)) (dilate t x)

variable {τ : Type*} {U : Ultrafilter τ}
    {A : τ → Type*} [∀ i, MetricSpace (A i)] [∀ i, Zero (A i)]
    {X : Type*} [MetricSpace X] [Zero X]

namespace Bass

variable (B : Bass U A X) {a b : ∀ i, A i} {x y : X}

lemma pair (ha : B.rep a x) (hb : B.rep b y) :
    Tendsto (fun i ↦ pairing (a i) (b i)) U (𝓝 (pairing x y)) :=
  ((((B.dist_rep ha B.zero).pow 2).add ((B.dist_rep hb B.zero).pow 2)).sub
    ((B.dist_rep ha hb).pow 2)).div_const _

def hull (s : ∀ i, Set (A i)) : Set X :=
  {x | ∃ a, B.rep a x ∧ ∀ᶠ i in U, a i ∈ s i}

lemma plain {s : ∀ i, Set (A i)} (hs : ∀ᶠ i in U, Plain (s i)) :
    Plain (B.hull s) where
  zero_mem := ⟨0, B.zero, hs.mono fun _ h ↦ h.zero_mem⟩
  add_mem := by
    rintro x y ⟨a, ax, ha⟩ ⟨b, by', hb⟩
    refine ⟨_, B.add ax by', ?_⟩
    filter_upwards [hs, ha, hb] with i h ia ib using h.add_mem ia ib
  dilate_mem := by
    rintro t x ⟨a, ax, ha⟩
    refine ⟨_, B.smul ax _, ?_⟩
    filter_upwards [hs, ha] with i h ia using h.dilate_mem _ ia
  pair_add := by
    rintro x y z ⟨a, ax, ha⟩ ⟨b, by', hb⟩ ⟨c, cz, hc⟩
    refine tendsto_nhds_unique_of_eventuallyEq (B.pair (B.add ax by') cz)
      ((B.pair ax cz).add (B.pair by' cz)) ?_
    filter_upwards [hs, ha, hb, hc] with i h ia ib ic using h.pair_add ia ib ic

variable [∀ i, CAT0Cone (A i)] (σ : ∀ i, A i)

theorem exists_bump (x : X) :
    ∃ z : UltraLimit U 1 σ, ∀ a, B.rep a x →
      Represents (fun i ↦ coneAdd (a i) (σ i)) z := by
  obtain ⟨a, ax⟩ := B.exists_rep x
  have hp : UltraBound U 1 σ (fun i ↦ coneAdd (a i) (σ i)) := by
    apply UltraBound.of_tendsto (C := dist x 0)
    simpa [dist_coneAdd_right] using B.dist_rep ax B.zero
  refine ⟨UltraLimit.mk _ hp, fun b hb ↦ (represents_mk _ hp).represents_iff.mpr ?_⟩
  have ht := B.dist_rep hb ax
  rw [dist_self] at ht
  simp only [Pi.one_apply, NNReal.coe_one, one_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ dist_nonneg) ?_
  exact fun i ↦ by simpa using dist_coneAdd_le (b i) (σ i) (a i) (σ i)

def bump (x : X) : UltraLimit U 1 σ := (B.exists_bump σ x).choose

theorem bump_dist (ax : B.rep a x) (hb : B.rep b y) :
    Tendsto (fun i ↦ dist (coneAdd (a i) (σ i)) (coneAdd (b i) (σ i))) U
      (𝓝 (dist (B.bump σ x) (B.bump σ y))) := by
  simpa [bump] using ((B.exists_bump σ x).choose_spec _ ax).tendsto_dist
    ((B.exists_bump σ y).choose_spec _ hb)

theorem bump_le (x y : X) : dist (B.bump σ x) (B.bump σ y) ≤ dist x y := by
  obtain ⟨a, ax⟩ := B.exists_rep x
  obtain ⟨b, by'⟩ := B.exists_rep y
  refine le_of_tendsto_of_tendsto' (B.bump_dist σ ax by') (B.dist_rep ax by') (fun i ↦ ?_)
  simpa using dist_coneAdd_le (a i) (σ i) (b i) (σ i)

theorem bump_eq (ax : B.rep a x) (hb : B.rep b y)
    (e : ∀ᶠ i in U, coneAdd (a i) (σ i) = coneAdd (b i) (σ i)) :
    B.bump σ x = B.bump σ y := by
  rw [← dist_eq_zero]
  refine tendsto_nhds_unique_of_eventuallyEq (B.bump_dist σ ax hb) tendsto_const_nhds ?_
  filter_upwards [e] with i hi using dist_eq_zero.mpr hi

theorem bump_plain {s : ∀ i, Set (A i)} (hs : ∀ᶠ i in U, Plain (s i))
    (hz : ∀ᶠ i in U, σ i ∈ s i) (hx : x ∈ B.hull s) (hy : y ∈ B.hull s) :
    dist (B.bump σ x) (B.bump σ y) = dist x y := by
  obtain ⟨a, ax, ha⟩ := hx
  obtain ⟨b, by', hb⟩ := hy
  refine tendsto_nhds_unique_of_eventuallyEq (B.bump_dist σ ax by') (B.dist_rep ax by') ?_
  filter_upwards [hs, ha, hb, hz] with i h ia ib iz using h.dist_add ia ib iz

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Bass
