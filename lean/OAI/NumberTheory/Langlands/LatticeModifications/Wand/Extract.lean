module

public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook

/-!
# From rank on an internal region to a finite priced array
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wand

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {S : I → Type} {U : UFrame I}

open scoped RankMetric in
/-- Rank on an internal region at one price can be approached from below by one
affordable subset of the region. Works even for a non-forming envelope, in which case
its rank here is just that of bottom and the empty subset suffices. -/
private lemma choose_region {A : Type*} [Lattice A] [Ranked A] [RankCC A]
    [Lowers A] [OrderBot A]
    (q : OrderSheet U S A) {s : Set (Σ i, S i)} {r w : ℝ}
    (lt : w < rk (q.surface.env (U.sees s) fun _ => r)) :
    ∃ t ⊆ s, q.writes t ∧ w < rk (q.take (t.indicator fun _ => r)) := by
  by_cases h : ∃ a, q.surface.Forms a (U.sees s) (fun _ => r)
  case neg =>
    rw [Surface.env, dite_eq_right h] at lt
    exact ⟨∅, Set.empty_subset s, q.writes_empty, lt.trans_le (rk_mono bot_le)⟩
  let T := {t : Set (Σ i, S i) // t ⊆ s ∧ q.writes t}
  let f (t : T) := q.take (t.val.indicator fun _ => r)
  have : Nonempty T := ⟨⟨∅, Set.empty_subset s, q.writes_empty⟩⟩
  have : IsDirectedOrder T := ⟨fun x y =>
    ⟨⟨_, Set.union_subset x.2.1 y.2.1, x.2.2.union y.2.2⟩,
      Set.subset_union_left, Set.subset_union_right⟩⟩
  have mono : Monotone f := by
    intro x y xy
    refine (q.files_tab x.2.2 r).take_mono (q.files_tab y.2.2 r) (.of_forall fun z => ?_)
    by_cases hz : z ∈ x.1
    · simp [hz, show z ∈ y.1 from xy hz]
    · simp [hz]
  have forms := Surface.forms_env h
  have lub : IsLUB (Set.range f) (q.surface.env (U.sees s) fun _ => r) := by
    constructor
    · rintro _ ⟨x,rfl⟩
      exact OrderSheet.covers_sees.mp forms.covers x.2.2 x.2.1
    · intro _ ha
      apply forms.le
      exact OrderSheet.covers_sees.mpr fun t ht hs => ha ⟨⟨t,hs,ht⟩,rfl⟩
  let := Ranked.metricSpace A
  have lim := (continuous_rk.tendsto _).comp (tendsto_atTop_isLUB mono lub)
  obtain ⟨t,ht⟩ := (lim.eventually (lt_mem_nhds lt)).exists
  exact ⟨t.1,t.2.1,t.2.2,ht⟩

variable [GenericKit.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]

private lemma enumerate (c : Capsule C S) (hv : c.Valid U)
    (v : Viewport U) {t} (writes : (c.book hv v).Writes t) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ i in U.f,
      ∃ L, ∃ x : Fin L → S i,
        (∀ y, y ∈ Set.range x ↔ ⟨i,y⟩ ∈ t) ∧ L * c.mass i ≤ B * c.unit i := by
  classical
  obtain ⟨k,hk⟩ := (c.writes_iff hv v t).mp writes
  filter_upwards [eventually_ge_atTop k] with B hB
  filter_upwards [hk] with i hi
  obtain ⟨l,hl,cost⟩ := hi
  let s := l.filter fun y => ⟨i,y⟩ ∈ t
  refine ⟨s.card, fun j => (s.equivFin.symm j).val, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨j,rfl⟩
      exact (Finset.mem_filter.mp (s.equivFin.symm j).property).2
    · intro hy
      exact ⟨s.equivFin ⟨y, Finset.mem_filter.mpr ⟨hl y hy, hy⟩⟩, by simp⟩
  · exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_filter_le ..)) (c.mass_pos i).le).trans
      (cost.trans (mul_le_mul_of_nonneg_right hB (c.unit_pos i).le))

/-- Microscopic arrays on a given internal region making any revenue
strictly below rank there, at one fixed height and fixed window width. -/
lemma extract [U.CI] [Serre.Available.{0}] (c : Capsule C S) (hv : c.Valid U)
    (v : Viewport U) (one : ∀ i, v.width i = 1)
    {s : Set (Σ i, S i)} {u r w : ℝ} (hr : r ≤ u)
    (lt : w < rk ((c.book hv v).book.surface.env (U.sees s) fun _ => r)) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ i in U.f,
      ∃ L, ∃ x : Fin L → S i,
        (∀ j, ⟨i,x j⟩ ∈ s) ∧ L * c.mass i ≤ B * c.unit i ∧
        w * c.unit i ≤ rk (Finset.univ.sup fun j => genTail u r (c.cut i (x j))) := by
  let b := c.book hv v
  obtain ⟨t,ts,writes,earn⟩ := choose_region b.book lt
  let p := t.indicator fun _ => r
  have file : b.book.Files p := b.book.files_tab writes r
  have bid : ∀ᶠ i in U.f, w * c.unit i ≤ rk (b.basket p i) := by
    filter_upwards [(b.shows_take file).tendsto.eventually (le_mem_nhds earn)] with i hi
    change w ≤ rk (b.basket p i) / (v.width i * c.unit i) at hi
    rwa [one, one_mul, le_div_iff₀ (c.unit_pos i)] at hi
  filter_upwards [enumerate c hv v writes] with B hB
  filter_upwards [hB, bid, b.basket_le_iff p file.pos, v.wide u] with i hi ei le hu
  rw [one, one_mul] at hu
  obtain ⟨L,x,hx,cost⟩ := hi
  refine ⟨L, x, fun j => ts ((hx _).mp ⟨j,rfl⟩), cost, ei.trans ?_⟩
  -- Each item from the basket is also available on the smaller window;
  -- pushing to the original viewport realizes it there.
  let g j := genTail u r (c.cut i (x j))
  change _ ≤ rk (Finset.univ.sup g)
  apply le_trans _ ((len _).sb_push_le (up (c.bundle i) hu) _)
  refine rk_mono ((le _).mpr fun y => ?_)
  by_cases hy : (⟨i,y⟩ : Σ i, S i) ∈ t
  · obtain ⟨j,rfl⟩ := (hx y).mpr hy
    change genTail _ (_ * t.indicator _ _) _ ≤ _
    rw [Set.indicator_of_mem hy, one, one_mul, ← genTail_up hr hu]
    exact Mor.push_mono _ (Finset.le_sup (f := g) (Finset.mem_univ j))
  · exact (b.item_free _ _ (by simp [p, hy])).trans_le bot_le

end OAI.NumberTheory.Langlands.LatticeModifications.Wand
