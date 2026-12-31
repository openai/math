module

public import OAI.Combinatorics.Langlands.StableFilter
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Two maximization devices

The first is a compactness principle for supermodular functions
on a ranked lattice. The second device is the symmetry principle
for supermodular objective on a finite power.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Random

open Combinatorics.Langlands
open Filter Topology
open scoped RankMetric

section compact

variable {L : Type*} [Lattice L] [Ranked L] [BoundedOrder L] [RankCC L]
    [MetricSpace L] [RankMetric L] {ι : Type*}

/-- Directed decreasing USC supermodular objectives. If at each point of
an interval some test falls below the threshold, there is a common test. -/
theorem uniform_test {a b : L} {w : ℝ} (f : ι → L → ℝ)
    (dir : Directed (· ≥ ·) f) (usc : ∀ i, UpperSemicontinuous (f i))
    (supm : ∀ i, Supermodular (f i))
    (bd : ∃ r i, ∀ x ∈ Set.Icc a b, f i x ≤ r)
    (pt : ∀ x ∈ Set.Icc a b, ∃ i, f i x < w) :
    ∃ i, ∀ x ∈ Set.Icc a b, f i x < w := by
  by_contra! bad
  let S := Set.Icc a b
  let R := {r | ∃ i, ∀ x ∈ S, f i x ≤ r}
  have low : w ∈ lowerBounds R := by
    rintro r ⟨i, h⟩
    obtain ⟨x, hx, ge⟩ := bad i
    exact ge.trans (h x hx)
  let v := sInf R
  have wv : w ≤ v := le_csInf bd low
  let P (p : ι × Set.Iio v) := {x | x ∈ S ∧ (p.2 : ℝ) < f p.1 x}
  let l := ⨅ p, 𝓟 (P p)
  have core (p) : ∀ᶠ x in l, x ∈ P p :=
    le_principal_iff.mp (iInf_le _ p)
  have : l.NeBot := by
    apply iInf_neBot_of_directed
    · rintro ⟨i, r, hr⟩ ⟨j, s, hs⟩
      obtain ⟨k, hi, hj⟩ := dir i j
      refine ⟨⟨k, max r s, show max r s < v from max_lt hr hs⟩,
        principal_mono.mpr ?_, principal_mono.mpr ?_⟩
      · exact fun x h => ⟨h.1, ((le_max_left r s).trans_lt h.2).trans_le (hi x)⟩
      · exact fun x h => ⟨h.1, ((le_max_right r s).trans_lt h.2).trans_le (hj x)⟩
    · rintro ⟨i, r, (hr : r < v)⟩
      rw [principal_neBot_iff]
      by_contra n
      have m : r ∈ R := ⟨i, fun x hx => le_of_not_gt fun h => n ⟨x, hx, h⟩⟩
      exact hr.not_ge (csInf_le ⟨w, low⟩ m)
  have step (p) : ∀ᶠ xy : L × L in l ×ˢ l,
      xy.1 ⊔ xy.2 ∈ P p ∧ xy.1 ⊓ xy.2 ∈ P p := by
    obtain ⟨i, r, (hr : r < v)⟩ := p
    obtain ⟨c, ⟨j, hj⟩, hc⟩ := exists_lt_of_csInf_lt bd
      (show v < 2 * v - r by linarith)
    obtain ⟨k, ki, kj⟩ := dir i j
    have ub (x) (hx : x ∈ S) : f k x ≤ c := (kj x).trans (hj x hx)
    have ev : ∀ᶠ x in l, x ∈ S ∧ (r + c) / 2 < f k x :=
      core ⟨k, (r + c) / 2, show (r + c) / 2 < v by linarith⟩
    filter_upwards [tendsto_fst.eventually ev, tendsto_snd.eventually ev]
    rintro ⟨x, y⟩ ⟨⟨hx, gx⟩, hx'⟩ ⟨⟨hy, gy⟩, hy'⟩
    change (r + c) / 2 < f k x at hx'
    change (r + c) / 2 < f k y at hy'
    have hs : x ⊔ y ∈ S := ⟨hx.trans le_sup_left, sup_le gx gy⟩
    have hi : x ⊓ y ∈ S := ⟨le_inf hx hy, inf_le_left.trans gx⟩
    have fs : r < f k (x ⊔ y) := by linarith [ub _ hi, supm k x y]
    have fi : r < f k (x ⊓ y) := by linarith [ub _ hs, supm k x y]
    exact ⟨⟨hs, fs.trans_le (ki _)⟩, ⟨hi, fi.trans_le (ki _)⟩⟩
  have stable : LatticeStable l :=
    ⟨tendsto_iInf.mpr (fun p => tendsto_principal.mpr ((step p).mono fun _ => And.left)),
      tendsto_iInf.mpr (fun p => tendsto_principal.mpr ((step p).mono fun _ => And.right))⟩
  obtain ⟨x, hx, -⟩ := stable.exists_greatest_cluster
  change ClusterPt x l at hx
  have xs : x ∈ S := by
    obtain ⟨_, i, -⟩ := bd
    obtain ⟨r, hr⟩ := exists_lt v
    by_contra n
    obtain ⟨_, h, h', -⟩ := ((hx.frequently (isClosed_Icc.isOpen_compl.mem_nhds n)).and_eventually
      (core ⟨i, r, hr⟩)).exists
    exact h h'
  obtain ⟨i, hi⟩ := pt x xs
  obtain ⟨r, hr, hr'⟩ := exists_between (hi.trans_le wv)
  obtain ⟨_, h, -, h'⟩ := ((hx.frequently (usc i x _ hr)).and_eventually
    (core ⟨i, r, hr'⟩)).exists
  exact h.not_gt h'

end compact

/-- Symmetry principle: to bound a bounded above supermodular objective
invariant under finite rotation, test just constants. -/
theorem symmetric_bound {L G : Type*} [Lattice L] [Fintype G] [AddGroup G]
    {f : (G → L) → ℝ} (supm : Supermodular f)
    (rot : ∀ x t, f (fun g => x (g + t)) = f x)
    {a b : L}
    (bd : ∃ c, ∀ x, (∀ g, x g ∈ Set.Icc a b) → f x ≤ c)
    {r : ℝ} (const : ∀ c ∈ Set.Icc a b, f (fun _ => c) ≤ r)
    (x₀) (hx₀ : ∀ g, x₀ g ∈ Set.Icc a b) :
    f x₀ ≤ r := by
  classical
  let ok (x : G → L) := ∀ g, x g ∈ Set.Icc a b
  let S := f '' {x | ok x}
  have ne : S.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  have sb : BddAbove S :=
    ⟨bd.choose, by rintro _ ⟨y, hy, rfl⟩; exact bd.choose_spec y hy⟩
  let v := sSup S
  have up (y) (hy : ok y) : f y ≤ v := le_csSup sb ⟨y, hy, rfl⟩
  apply (up x₀ hx₀).trans
  by_contra! bad
  let δ := (v - r) / ((Fintype.card G : ℝ) + 1)
  have d : 0 < δ := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨_, ⟨x, (hx : ok x), rfl⟩, fx⟩ := exists_lt_of_lt_csSup ne (sub_lt_self v d)
  have aux (s : Finset G) :
      ∃ y, (∀ g, a ≤ y g) ∧ (∀ b', (∀ g, x g ≤ b') → ∀ g, y g ≤ b') ∧
        (∀ t ∈ s, ∀ g, x (g + t) ≤ y g) ∧ v - (s.card + 1 : ℝ) * δ < f y := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨x, fun g => (hx g).1, fun _ h => h, by simp, by simpa⟩
    | @insert t s ht ih =>
      obtain ⟨y, a', b', hs, fy⟩ := ih
      let z (g) := x (g + t)
      refine ⟨y ⊔ z, fun g => (a' g).trans le_sup_left,
        fun b'' h g => sup_le (b' _ h g) (h (g + t)), ?_, ?_⟩
      · intro u hu g
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact le_sup_right
        exact (hs u hu g).trans le_sup_left
      · have lo : ok (y ⊓ z) := fun g =>
          ⟨le_inf (a' g) (hx (g + t)).1, inf_le_right.trans (hx (g + t)).2⟩
        rw [Finset.card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
        have fz : f z = f x := rot _ _
        linarith [supm y z, up _ lo]
  obtain ⟨y, a', b', hs, fy⟩ := aux Finset.univ
  have k (g h : G) : x g ≤ y h := by simpa using hs (-h + g) (Finset.mem_univ _) h
  have e (g h) : y g ≤ y h := b' _ (k · h) g
  have q := const (y 0) ⟨a' 0, b' _ (fun g => (hx g).2) 0⟩
  have val : ((Fintype.card G : ℝ) + 1) * δ = v - r := mul_div_cancel₀ _ (by positivity)
  rw [Finset.card_univ, val, sub_sub_cancel,
    show y = (fun _ => y 0) from funext fun g => le_antisymm (e g 0) (e 0 g)] at fy
  exact q.not_gt fy

end OAI.NumberTheory.Langlands.FundamentalCurve.Random
