module

public import Mathlib.Algebra.Group.Indicator
public import OAI.NumberTheory.Langlands.UFrame.Sky
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.LatticeModifications.Convex
import Mathlib.Tactic.Linarith

/-!
# Offers from arrays

An array here is an internal page of requests with bounded fees and affordable
positive support. Affordable sets only have to form an ideal containing the null
ones, invariant under a.e. directed inclusion (`writes`). The order data is
`take` on such pages. It preserves max and lowering.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open Set Filter

variable {I : Type*} {S : I → Type*}

/-- Eventually = fibrewise a.e. -/
def UFrame.sites (U : UFrame I) (S : I → Type*) : Filter (Σ i, S i) :=
  comap Sigma.fst U.f

lemma UFrame.eventually_sites {U : UFrame I} {p : (Σ i, S i) → Prop} :
    (∀ᶠ x in U.sites S, p x) ↔ ∀ᶠ i in U.f, ∀ y, p ⟨i, y⟩ := by
  constructor
  · exact fun ⟨_, hs, h⟩ => mem_of_superset hs fun _ hi _ => h hi
  · exact fun h => ⟨_, h, fun x hx => hx x.2⟩

lemma UFrame.Sky.le_sites {U : UFrame I} (x : U.Sky S) : x.f ≤ U.sites S :=
  map_le_iff_le_comap.mp x.tendsto

lemma UFrame.sees_subset {U : UFrame I} {s t : Set (Σ i, S i)} :
    U.sees s ⊆ U.sees t ↔ ∀ᶠ x in U.sites S, x ∈ s → x ∈ t :=
  by rw [UFrame.eventually_sites, UFrame.sees_subset_iff]

namespace LatticeModifications

/-- Admissibility of a page of fee requests. -/
structure OrderSheet.CanFile (U : UFrame I) (w : Set (Σ i, S i) → Prop) (p : (Σ i, S i) → ℝ) : Prop where
  above : ∃ H, ∀ᶠ x in U.sites S, p x ≤ H
  pos : w {x | 0 < p x}

/-- Order data for arrays. -/
structure OrderSheet (U : UFrame I) (S : I → Type*) (A : Type*)
    [Lattice A] [Ranked A] [Lowers A] [OrderBot A] where
  writes : Set (Σ i, S i) → Prop
  take : ((Σ i, S i) → ℝ) → A
  writes_empty : writes ∅
  writes_union : ∀ {s t}, writes s → writes t → writes (s ∪ t)
  writes_sub : ∀ {s t}, writes t → (∀ᶠ x in U.sites S, x ∈ s → x ∈ t) → writes s
  take_zero : take (fun _ => 0) = ⊥
  take_mono' : ∀ {p q}, OrderSheet.CanFile U writes p → OrderSheet.CanFile U writes q →
    (∀ᶠ x in U.sites S, p x ≤ max (q x) 0) → take p ≤ take q
  take_max' : ∀ {p q}, OrderSheet.CanFile U writes p → OrderSheet.CanFile U writes q →
    take (fun x => max (p x) (q x)) = take p ⊔ take q
  take_sub' : ∀ {p a}, OrderSheet.CanFile U writes p → 0 ≤ a →
    take (fun x => p x - a) = lower a (take p)

namespace OrderSheet
variable {A : Type*} {U : UFrame I}
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
variable {B : OrderSheet U S A} {p q : (Σ i, S i) → ℝ} {s t : Set (Σ i, S i)} {c d : ℝ}

abbrev Files (B : OrderSheet U S A) := CanFile U B.writes

lemma writes.subset (w : B.writes t) (h : s ⊆ t) : B.writes s :=
  B.writes_sub w (.of_forall fun _ => (@h _))

lemma writes.union (w : B.writes s) (v : B.writes t) : B.writes (s ∪ t) :=
  B.writes_union w v

lemma files_tab (B : OrderSheet U S A) (hs : B.writes s) (c : ℝ) :
    B.Files (s.indicator fun _ => c) := by
  refine ⟨⟨max c 0, .of_forall fun x => ?_⟩, hs.subset fun x hx => ?_⟩
  · by_cases h : x ∈ s <;> simp [h]
  · by_contra h
    simp [h] at hx

lemma files_zero (B : OrderSheet U S A) : B.Files (fun _ => 0) :=
  ⟨⟨0, .of_forall fun _ => le_rfl⟩, by simpa using B.writes_empty⟩

namespace Files

lemma take_mono (hp : B.Files p) (hq : B.Files q) (h : ∀ᶠ x in U.sites S, 0 < p x → p x ≤ q x) :
    B.take p ≤ B.take q := by
  apply B.take_mono' hp hq

  filter_upwards [h] with x hx
  exact (le_or_gt (p x) 0).elim (fun e => e.trans (le_max_right ..)) (fun e => (hx e).trans (le_max_left ..))

lemma free (hp : B.Files p) (h : ∀ᶠ x in U.sites S, p x ≤ 0) :
    B.take p = ⊥ :=
  le_bot_iff.mp (le_trans (hp.take_mono B.files_zero (h.mono fun _ e _ => e)) B.take_zero.le)

lemma take_max (hp : B.Files p) (hq : B.Files q) :
    B.take (fun x => max (p x) (q x)) = B.take p ⊔ B.take q := B.take_max' hp hq

lemma take_sub (hp : B.Files p) (hc : 0 ≤ c) :
    B.take (fun x => p x - c) = lower c (B.take p) := B.take_sub' hp hc

lemma of_le (hp : B.Files p) (h : ∀ᶠ x in U.sites S, 0 < q x → q x ≤ p x) : B.Files q := by
  obtain ⟨⟨H, hH⟩, w⟩ := hp
  refine ⟨⟨max H 0, ?_⟩, B.writes_sub w ?_⟩
  · filter_upwards [h, hH] with x hx px
    rcases le_or_gt (q x) 0 with e | e
    · exact e.trans (le_max_right ..)
    exact ((hx e).trans px).trans (le_max_left ..)
  · exact h.mono fun x hx (e : 0 < q x) => e.trans_le (hx e)

lemma indicator (hp : B.Files p) (s : Set (Σ i, S i)) : B.Files (s.indicator p) :=
  hp.of_le (.of_forall fun x => by by_cases h : x ∈ s <;> simp [h])

lemma sub (hp : B.Files p) (hc : 0 ≤ c) : B.Files (fun x => p x - c) :=
  hp.of_le (.of_forall fun _ _ => sub_le_self _ hc)

lemma max (hp : B.Files p) (hq : B.Files q) : B.Files (fun x => max (p x) (q x)) := by
  obtain ⟨⟨H, hH⟩, w⟩ := hp
  obtain ⟨⟨H', hH'⟩, w'⟩ := hq
  exact ⟨⟨_, hH.mp (hH'.mono fun _ y x => max_le_max x y)⟩,
    (w.union w').subset fun x (e : 0 < Max.max (p x) (q x)) => lt_max_iff.mp e⟩

lemma take_union_le (hp : B.Files p) (s t : Set (Σ i, S i)) :
    B.take ((s ∪ t).indicator p) ≤ B.take (s.indicator p) ⊔ B.take (t.indicator p) := by
  rw [← (hp.indicator s).take_max (hp.indicator t)]
  refine (hp.indicator _).take_mono ((hp.indicator s).max (hp.indicator t)) (.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · simp [hx]
  by_cases ex : x ∈ t <;> simp [hx, ex]

end Files
end OrderSheet
end LatticeModifications
end OAI.NumberTheory.Langlands

/-! ## Secants -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α]
variable {s t : ℝ}

/-- Moving the left endpoint left can only lower the average incoming slope. -/
lemma clip_div_anti (x y : α) (hs : 0 < s) (st : s ≤ t) :
    clip x y t / t ≤ clip x y s / s := by
  have ht := hs.trans_le st
  rw [div_le_iff₀ ht, div_mul_eq_mul_div, mul_div_assoc]
  have a := div_nonneg hs.le ht.le
  have b := sub_nonneg.mpr ((div_le_one ht).mpr st)
  have e := (concaveOn_clip x y).2 (Set.mem_Ici.mpr ht.le) (Set.mem_Ici.mpr le_rfl) a b (add_sub_cancel ..)
  simp only [mul_zero, clip_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ ht.ne'] at e
  rw [mul_div_assoc', le_div_iff₀ hs, ← div_le_iff₀ ht, mul_comm _ s, ← div_mul_eq_mul_div]
  exact e

lemma TailLE_of_lower (x y : α) (hs : 0 < s) :
    TailLE (lower s x) y (clip x y s / s) := by
  intro t ht
  have e := (div_le_iff₀ (add_pos ht hs)).mp (clip_div_anti x y hs (le_add_of_nonneg_left ht.le))
  rw [mul_add, div_mul_cancel₀ _ hs.ne'] at e
  conv_lhs at e => rw [clip, lower_add ht.le hs.le]
  unfold clip at *
  linarith

lemma le_of_lower_le {x x' y : α} (hx : x ≤ lower s x') (hs : 0 < s)
    (h : ∀ ε, 0 < ε → lower ε x ≤ y) : x ≤ y := by
  have t := (TailLE_of_lower x' y hs).le hx le_rfl
  apply gap_nonpos.mp
  by_contra! g
  obtain ⟨ε, he, hε⟩ := exists_pos_mul_lt g (clip x' y s / s)
  rw [mul_comm] at hε
  exact hε.not_ge (t.gap_le he.le (h ε he))

end OAI.NumberTheory.Langlands.LatticeModifications

/-! ## The array surface -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.OrderSheet
open Set Filter

variable {I : Type*} {S : I → Type*} {A : Type*} {U : UFrame I}
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
variable {B : OrderSheet U S A} {p q : (Σ i, S i) → ℝ} {s t : Set (Σ i, S i)} {c d : ℝ}
variable {D E : Set (U.Sky S)} {h g : U.Sky S → ℝ} {a b : A} {x : U.Sky S}

/-- Clearance on an internal region, at a constant fee. -/
def Clear (B : OrderSheet U S A) (a : A) (s : Set (Σ i, S i)) (c : ℝ) : Prop :=
  ∀ ⦃t⦄, B.writes t → t ⊆ s → B.take (t.indicator fun _ => c) ≤ a

lemma clear_free (hc : c ≤ 0) : B.Clear a s c := by
  intro t w _
  exact le_trans ((B.files_tab w c).free (.of_forall fun x => by
    by_cases e : x ∈ t <;> simp [e, hc])).le bot_le

lemma Clear.down (h : B.Clear a s c) (e : d ≤ c) : B.Clear a s d := by
  intro t w r
  exact le_trans ((B.files_tab w d).take_mono (B.files_tab w c) (.of_forall fun x => by
    by_cases hx : x ∈ t <;> simp [hx, e])) (h w r)

/-- The array surface: to bear fee c at a site means each lesser fee is
entirely captured on some clopen neighborhood of the site. -/
def surface (B : OrderSheet U S A) : Surface (U.Sky S) A where
  bears a x c := ∀ d < c, ∃ s, x ∈ U.sees s ∧ B.Clear a s d

  up' h le d hd := by
    obtain ⟨s, e, r⟩ := h d hd
    exact ⟨s, e, fun _ w t => (r w t).trans le⟩
  down' h le e t := h e (t.trans_le le)
  zero' _ _ _ hd := ⟨_, Filter.univ_mem, clear_free hd.le⟩
  close' h d hd := (exists_between hd).elim fun _ e => h _ e.2 d e.1

lemma Clear.covers (e : B.Clear a s c) :
    B.surface.Covers a (U.sees s) (fun _ => c) :=
  fun _ hx _ hd => ⟨s, hx, e.down hd.le⟩

lemma Clear.lower_fee (e : B.Clear a s c) (hd : 0 ≤ d) :
    B.Clear (lower d a) s (c-d) := by
  intro t w r
  apply le_trans _ (lower_mono d (e w r))
  rw [← (B.files_tab w c).take_sub hd]
  refine (B.files_tab w _).take_mono ((B.files_tab w c).sub hd) ?_
  exact .of_forall fun x => by by_cases hx : x ∈ t <;> simp [hx]

lemma bears_lower (e : B.surface.bears a x c) (hd : 0 ≤ d) :
    B.surface.bears (lower d a) x (c-d) := by
  intro r hr
  obtain ⟨s, hx, h⟩ := e _ (lt_sub_iff_add_lt.mp hr)
  exact ⟨s, hx, add_sub_cancel_right r d ▸ h.lower_fee hd⟩

lemma covers_lower (e : B.surface.Covers a D h) (hd : 0 ≤ d) :
    B.surface.Covers (lower d a) D (fun x => h x - d) :=
  fun _ hx => bears_lower (e _ hx) hd

/-- The internal page lies within the external prescription. -/
def Within (D : Set (U.Sky S)) (h : U.Sky S → ℝ) (p : (Σ i, S i) → ℝ) : Prop :=
  ∀ ⦃x : U.Sky S⦄ ⦃c⦄, 0 < c → x ∈ U.sees {y | c ≤ p y} → x ∈ D ∧ c ≤ h x

lemma Within.max (f : Within D h p) (g : Within D h q) :
    Within D h (fun y => max (p y) (q y)) := by
  intro x c hc hx
  have : x ∈ U.sees {y | c ≤ p y} ∪ U.sees {y | c ≤ q y} := by
    rw [← U.sees_union]
    exact U.sees_mono (fun _ e => le_max_iff.mp (mem_ofPred.mp e)) hx
  exact Or.elim this (f hc) (g hc)

lemma Within.sub (f : Within D h p) (hd : 0 ≤ d) :
    Within D (fun x => h x - d) (fun y => p y - d) := by
  intro x c hc hx
  simp only [le_sub_iff_add_le] at *
  exact f (add_pos_of_pos_of_nonneg hc hd) hx

lemma within_zero : Within D h (fun _ => 0) :=
  fun _ _ hc hx => False.elim ((Filter.nonempty_of_mem hx).elim fun _ e => hc.not_ge e)

lemma within_tab (e : ∀ x ∈ U.sees s, x ∈ D ∧ c ≤ h x) :
    Within D h (s.indicator fun _ => c) := by
  intro x d hd hx
  have t : ∀ᶠ y in x.f, y ∈ s ∧ d ≤ c := by
    filter_upwards [show ∀ᶠ y in x.f, d ≤ s.indicator (fun _ => c) y from hx] with y hy

    by_cases h : y ∈ s
    · simpa [h] using hy
    · simp [h, hd.not_ge] at hy
  obtain ⟨xD, hx⟩ := e _ (t.mono fun _ => And.left)
  exact ⟨xD, le_trans t.exists.choose_spec.2 hx⟩

lemma Files.le_of_sub (hp : B.Files p) (e : ∀ ε, 0 < ε → B.take (fun y => p y - ε) ≤ a) :
    B.take p ≤ a := by
  obtain ⟨H, hH⟩ := hp.above
  have f := B.files_tab hp.pos (H+1)
  have m := hp.take_mono (f.sub zero_le_one) (by
      filter_upwards [hH] with y hy
      intro e
      simp [e, hy])
  rw [f.take_sub zero_le_one] at m
  exact le_of_lower_le m one_pos (fun ε hε => hp.take_sub hε.le ▸ e ε hε)

/-- All pages lying within a covered prescription are captured. -/
lemma covers_take (e : B.surface.Covers a D h) (hp : B.Files p) (f : Within D h p) :
    B.take p ≤ a := by
  apply hp.le_of_sub
  intro ε hε
  let q y := p y - ε
  have hq : B.Files q := hp.sub hε.le
  suffices ∃ s, U.sees {y | ε ≤ p y} ⊆ U.sees s ∧ B.take (s.indicator q) ≤ a by
    obtain ⟨s, sub, le⟩ := this
    refine le_trans (hq.take_mono (hq.indicator s) ?_) le
    filter_upwards [UFrame.sees_subset.mp sub] with y hy
    intro e
    rw [indicator_of_mem (hy (le_of_lt (sub_pos.mp e)))]
  refine U.compact_induction (U.isClopen_sees {y | ε ≤ p y}).isClosed.isCompact
    (fun s => B.take (s.indicator q) ≤ a) ?_ ?_ ?_
  · simp [B.take_zero]
  · exact fun _ _ l r => le_trans (hq.take_union_le ..) (sup_le l r)
  intro x hx
  obtain ⟨xD, hx⟩ := f hε hx
  obtain ⟨c, hc, ch⟩ := exists_between (sub_lt_self (h x) hε)
  have hce := sub_lt_iff_lt_add.mp hc
  have hεc : 0 < c + ε := (hε.trans_le hx).trans hce
  obtain ⟨t, xt, g⟩ := e x xD c ch
  let s := t ∩ {y | c + ε ≤ p y}ᶜ
  refine ⟨s, ?_, ?_⟩
  · rw [U.sees_inter, U.sees_compl]
    exact ⟨xt, fun h => hce.not_ge (f hεc h).2⟩
  have w := (hq.indicator s).pos
  apply le_trans _ (g w (by
    intro y hy
    by_cases ys : y ∈ s
    · exact ys.1
    · simp [ys] at hy))
  refine (hq.indicator s).take_mono (B.files_tab w c) (.of_forall fun y hy => ?_)
  rw [indicator_of_mem (show y ∈ {x | 0 < s.indicator q x} from hy)]
  by_cases ys : y ∈ s
  · rw [indicator_of_mem ys]
    exact sub_le_iff_le_add.mpr (le_of_not_ge ys.2)
  · simp [ys] at hy

lemma covers_iff (e : Soft D h) :
    B.surface.Covers a D h ↔ ∀ ⦃p⦄, B.Files p → Within D h p → B.take p ≤ a := by
  refine ⟨fun he _ => covers_take he, ?_⟩
  intro g x hx c hc
  rcases le_total c 0 with hc0 | hc0
  · exact ⟨_, Filter.univ_mem, clear_free hc0⟩

  obtain ⟨s, xs, se⟩ := U.sees_basis ((e.isOpen c hc0).mem_nhds ⟨hx, hc⟩)
  refine ⟨s, xs, fun _ w t => g (B.files_tab w c) (within_tab fun _ y => ?_)⟩
  exact ⟨(se (U.sees_mono t y)).1, (se (U.sees_mono t y)).2.le⟩

/-- For clopens, coverage at a constant fee is exactly internal clearance. -/
lemma covers_sees :
    B.surface.Covers a (U.sees s) (fun _ => c) ↔ B.Clear a s c :=
  ⟨fun e _ w sub => covers_take e (B.files_tab w c) (within_tab fun _ y => ⟨U.sees_mono sub y, le_rfl⟩),
   Clear.covers⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OrderSheet

/-! ## Forming envelopes -/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Set Filter

lemma directed_rank_limit {α : Type*} [Lattice α] [Ranked α]
    (s : Set α) (hne : s.Nonempty) (dir : DirectedOn (· ≤ ·) s)
    {b : ℝ} (h : ∀ x ∈ s, rk x ≤ b)
    {t} (c : letI := Ranked.metricSpace α; IsComplete t) (st : s ⊆ t) :
    ∃ a, a ∈ upperBounds s ∧ ∀ ε, 0 < ε → ∃ x ∈ s, gap a x < ε := by
  let := Ranked.metricSpace α
  let := RankMetric.orderClosedTopology α
  have : Nonempty s := hne.to_subtype
  have : IsDirectedOrder s := ⟨dir.directed_val⟩
  let g (x : s) := rk (x : α)
  have hg : BddAbove (range g) := ⟨b, by rintro _ ⟨x, rfl⟩; exact h _ x.prop⟩
  -- Cauchy argument as in RankedLimit
  have hc : Cauchy (map ((↑) : s → α) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (sub_lt_self (iSup g) (half_pos he))
    refine ⟨Metric.ball (x : α) (ε/2), ?_, fun y hy z hz => ?_⟩
    · rw [mem_map]
      filter_upwards [eventually_ge_atTop x] with y hxy
      change dist (y : α) x < ε / 2
      rw [dist_comm, dist_eq_rdist, rdist_of_le hxy]
      change g y - g x < _
      linarith [le_ciSup hg y]
    · exact (dist_triangle_right y z x).trans_lt (by
        simpa only [add_halves] using add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hz))
  obtain ⟨a, -, ha⟩ := c _ hc (le_principal_iff.mpr
    (mem_map.mpr (Eventually.of_forall fun x : s => st x.prop)))
  change Tendsto _ _ _ at ha
  refine ⟨a, fun x hx => ge_of_tendsto ha (eventually_ge_atTop (⟨x, hx⟩ : s)), fun ε hε => ?_⟩

  obtain ⟨x, hx⟩ := (Metric.tendsto_nhds.mp ha ε hε).exists
  rw [dist_comm, dist_eq_rdist] at hx
  exact ⟨_, x.prop, (gap_le_rdist ..).trans_lt hx⟩

/-- Complete upon restriction to a fixed width. -/
def CompleteThrough (A : Type*) [Lattice A] [Ranked A] [Lowers A] [OrderBot A] : Prop :=
  letI := Ranked.metricSpace A
  ∀ H, IsComplete {x : A | lower H x = ⊥}

namespace OrderSheet
variable {I : Type*} {S : I → Type*} {A : Type*} {U : UFrame I}
variable [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
variable {B : OrderSheet U S A} {p q : (Σ i, S i) → ℝ} {s t : Set (Σ i, S i)} {c d : ℝ}
variable {D E : Set (U.Sky S)} {h g : U.Sky S → ℝ} {a b : A}

def terms (B : OrderSheet U S A) (D : Set (U.Sky S)) (h : U.Sky S → ℝ) : Set A :=
  {x | ∃ p, B.Files p ∧ Within D h p ∧ B.take p = x}

lemma terms_nonempty : (B.terms D h).Nonempty :=
  ⟨_, _, B.files_zero, within_zero, rfl⟩

lemma terms_sup (ha : a ∈ B.terms D h) (hb : b ∈ B.terms D h) :
    a ⊔ b ∈ B.terms D h := by
  obtain ⟨_, hp, hp', rfl⟩ := ha
  obtain ⟨_, hq, hq', rfl⟩ := hb
  exact ⟨_, hp.max hq, hp'.max hq', hp.take_max hq⟩

lemma upper (e : B.surface.Covers a D h) : a ∈ upperBounds (B.terms D h) := by
  rintro _ ⟨_, hp, f, rfl⟩
  exact covers_take e hp f

lemma forms_of_approx (e : B.surface.Covers a D h)
    (ap : ∀ ε, 0 < ε → ∃ x ∈ B.terms D h, gap a x < ε) :
    B.surface.Forms a D h := by
  intro s hs z
  refine ⟨fun le => (covers_lower e hs).up le, fun ez => ?_⟩
  rw [← gap_nonpos]
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨_, ⟨_, hp, f, rfl⟩, g⟩ := ap ε hε
  have cp := covers_take ez (hp.sub hs) (f.sub hs)
  rw [hp.take_sub hs] at cp
  exact (gap_anti_right cp _).trans ((gap_lower_le ..).trans g.le)

private lemma forms_of_bdd (e : Soft D h) {c : ℝ} (r : ∀ x ∈ B.terms D h, rk x ≤ c)
    {t} (comp : letI := Ranked.metricSpace A; IsComplete t) (sub : B.terms D h ⊆ t) :
    B.surface.Forms (B.surface.env D h) D h ∧
    ∀ ε, 0 < ε → ∃ x ∈ B.terms D h, gap (B.surface.env D h) x < ε := by
  obtain ⟨a, ha, ap⟩ := directed_rank_limit _ terms_nonempty
    (fun _ hx _ hy => ⟨_, terms_sup hx hy, le_sup_left, le_sup_right⟩) r comp sub
  have fa := forms_of_approx ((covers_iff e).mpr (fun _ hp f => ha ⟨_, hp, f, rfl⟩)) ap
  rw [fa.env]
  exact ⟨fa, ap⟩

private lemma forms_cover [RankCC A] (e : Soft D h) (r : B.surface.Covers a D h) :
    B.surface.Forms (B.surface.env D h) D h ∧
    ∀ ε, 0 < ε → ∃ x ∈ B.terms D h, gap (B.surface.env D h) x < ε :=
  forms_of_bdd e (fun _ hx => rk_mono (upper r hx)) (RankCC.complete ⊥ a)
    fun _ hx => ⟨bot_le, upper r hx⟩

lemma forms_of_covers [RankCC A] (e : Soft D h) (r : B.surface.Covers a D h) :
    B.surface.Forms (B.surface.env D h) D h := (forms_cover e r).1

lemma approx [RankCC A] (e : Soft D h) (r : B.surface.Forms a D h)
    (ε : ℝ) (he : 0 < ε) :
    ∃ p, B.Files p ∧ Within D h p ∧ gap a (B.take p) < ε := by
  obtain ⟨_, ⟨_, hp, f, rfl⟩, g⟩ := (forms_cover e r.covers).2 ε he
  exact ⟨_, hp, f, r.env ▸ g⟩

lemma rich_of_covers [RankCC A] (e : ∀ c : ℝ, ∃ a, B.surface.Covers a D (fun _ => c)) :
    B.surface.Rich D := by
  intro E s h f
  obtain ⟨H, hH⟩ := f.above
  obtain ⟨_, e⟩ := e H
  exact forms_of_covers f ((e.subdomain s).down hH)

lemma take_killed (hp : B.Files p) {H : ℝ} (hH : ∀ x ∈ D, h x ≤ H)
    (H0 : 0 ≤ H) (f : Within D h p) :
    lower H (B.take p) = ⊥ := by
  apply le_bot_iff.mp
  rw [← hp.take_sub H0]
  exact covers_take
    (B.surface.covers_free (fun x hx => sub_nonpos.mpr (hH x hx))) (hp.sub H0) (f.sub H0)

lemma forms_of_rank (e : Soft D h) (comp : CompleteThrough A)
    {c : ℝ} (r : ∀ ⦃p⦄, B.Files p → Within D h p → rk (B.take p) ≤ c) :
    B.surface.Forms (B.surface.env D h) D h := by
  obtain ⟨H, hH⟩ := e.above
  refine (forms_of_bdd e (c := c) ?_ (comp (max H 0)) ?_).1
  · rintro _ ⟨_, hp, f, rfl⟩
    exact r hp f
  · rintro _ ⟨_, hp, f, rfl⟩
    exact take_killed hp (fun x hx => (hH x hx).trans (le_max_left ..)) (le_max_right ..) f

end OrderSheet
end OAI.NumberTheory.Langlands.LatticeModifications
