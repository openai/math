module

public import OAI.NumberTheory.Langlands.LProfile.Shave
import OAI.NumberTheory.Langlands.Profile.Cell.CellOps

/-! Projection stations, each with cells to emit along edges. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup Finset Classical
open scoped Ac

variable {ι : Type}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

structure Station (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] (ι : Type) where
  band : Set (TimeGroup G)
  cells : Finset (Bool × ℕ)
  send : Bool × ℕ → LProfile G
  take : Bool × ℕ → ι → LProfile G

namespace Station

variable (s : Station G ι)

def area (c : Finset (Bool × ℕ)) : ℝ := ∑ k ∈ c, (s.send k).mass
def beam (c : Finset (Bool × ℕ)) : LProfile G := ∑ k ∈ c, s.send k

def paid := {k ∈ s.cells | k.1}
lemma paid_subset : s.paid ⊆ s.cells := filter_subset ..
abbrev total := s.area s.cells
abbrev tax := s.area s.paid
abbrev full := s.beam s.cells
abbrev fee := s.beam s.paid

structure Good : Prop where
  send (k) : Function.support (s.send k) ⊆ s.band
  take (k j) : Function.support (s.take k j) ⊆ s.band
  apart {k l} : k ≠ l → Disjoint (Function.support (s.send k)) (Function.support (s.send l))

lemma mass_beam (c) : (s.beam c).mass = s.area c := by
  unfold beam area
  induction c using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

lemma area_mono : Monotone s.area := fun _ _ h =>
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => LProfile.mass_nonneg _

lemma beam_support (c) :
    Function.support (s.beam c) ⊆ ⋃ k ∈ c, Function.support (s.send k) := by
  intro x
  contrapose!
  simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not, ne_eq, beam,
    LProfile.sum_apply]
  exact fun h => sum_eq_zero h

variable {s}
lemma Good.support (h : s.Good) (c) : Function.support (s.beam c) ⊆ s.band :=
  (s.beam_support c).trans <| Set.iUnion₂_subset fun k _ => h.send k

end Station

structure Network (s : ι → Station G ι) (P : ι → ι → LProfile G) (m : ι → ι → ℝ) :
    Prop where
  good (i) : (s i).Good
  rect (i k j) : (P i j).Rect ((s i).take k j) ((s i).send k)
  mass (i k j) : ((s i).take k j).mass = m i j
  apart {i j} : i ≠ j → Disjoint (s i).band (s j).band

private lemma zones {G : Type} [Group G] {K : Type} [Countable K] (M : ℝ) (hM : 0 ≤ M) :
    ∃ (z : K → TimeGroup G) (B : K → Set (TimeGroup G)),
      (Pairwise fun k l => Disjoint (B k) (B l)) ∧
      ∀ k x, |(x * (z k)⁻¹).1.toAdd| ≤ M → x ∈ B k := by
  obtain ⟨e, he⟩ := exists_injective_nat K
  let d (k : K) : ℝ := (2*M+1) * e k
  let B (k : K) := {x : TimeGroup G | |x.1.toAdd - d k| ≤ M}
  refine ⟨fun k => (Multiplicative.ofAdd (d k), 1), B, ?_, fun k x => ?_⟩
  · have h (k l) (hlt : e k < e l) : Disjoint (B k) (B l) := by
      have hle : (e k : ℝ) + 1 ≤ e l := by exact_mod_cast hlt
      rw [Set.disjoint_left]
      simp only [B, Set.mem_ofPred, d, abs_le]
      rintro x ⟨_, h1⟩ ⟨h2, _⟩
      nlinarith
    intro k l hne
    rcases lt_or_gt_of_ne (he.ne hne) with t|t
    · exact h k l t
    · exact (h l k t).symm
  · exact id

private def times (n : Bool → ℕ) (b : Bool) :=
  ({b} : Finset Bool) ×ˢ range (n b)

private def timesAll (n : Bool → ℕ) :=
  times n true ∪ times n false

private lemma times_sum (n : Bool → ℕ) (b : Bool) (f : Bool → ℝ) :
    ∑ k ∈ times n b, f k.1 = (n b : ℝ) * f b := by
  simp [times]

private lemma times_disjoint (n) : Disjoint (times n true) (times n false) := by
  simp [disjoint_left, times]

private lemma times_paid (n) : {k ∈ timesAll n | k.1} = times n true := by
  ext ⟨b,k⟩
  cases b <;> simp [timesAll, times]

theorem exists_network [T2Space G] [SecondCountableTopology G] [Fintype ι]
    {P : ι → ι → LProfile G} (hc : ∀ i j, Continuous (P i j))
    {w d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (hw : ∀ i, d i ≤ w i) (N : ℕ) :
    ∃ s, Network s P (fun i j => ((P i j).shave N).mass) ∧
      (∀ i, (s i).total = w i) ∧ ∀ i, (s i).tax = d i := by
  let M : ℝ := N + 1
  have hM : {z : TimeGroup G | |z.1.toAdd| ≤ M} ∈ 𝓝 (1 : TimeGroup G) := by
    refine (show Continuous (fun z : TimeGroup G => |z.1.toAdd|) from ?_).continuousAt
      (ge_mem_nhds ?_)
    · fun_prop
    · simp [M]; positivity
  obtain ⟨z, B, hdj, hmem⟩ := zones (K := ι × Bool × ℕ) (G := G) M (by unfold M; positivity)
  let area (i : ι) (b : Bool) := if b then d i else w i - d i
  have ha (i b) : 0 ≤ area i b := by
    cases b
    · exact sub_nonneg.mpr (hw i)
    · exact hd i
  let Q (i j) := (P i j).shave N
  have hex (i b) : ∃ (n : ℕ) (F : LProfile G), n * F.mass = area i b ∧
      (∀ j, (P i j).Rect (Q i j) F) ∧ (∀ x, F x ≠ 0 → |x.1.toAdd| ≤ M) := by
    obtain ⟨U,hU,c,hc',hr⟩ :=
      LProfile.rect_shave_finset N univ (P i) (fun j _ => hc i j)
    obtain ⟨D,f,n,hD,_,he,_,ht⟩ := Profile.Cell.exists_repeat_layer
      (Profile.eventually_thin_mem (inter_mem hU hM) hc') hc' (ha i b)
    rw [Profile.thin_one] at ht
    refine ⟨n, LProfile.ofProfile _ (Profile.Cell.lsc_layer hD f), he, fun j =>
      hr _ (fun x hx => ⟨(ht.1 hx.ne').1, ht.2 x⟩) _ (mem_univ j), fun x hx => (ht.1 hx).2⟩
  choose n F he hr ht using hex
  let s (i : ι) : Station G ι :=
    ⟨⋃ k, B (i,k), timesAll (n i), fun k => (F i k.1).right (z (i,k)),
      fun k j => (Q i j).right (z (i,k))⟩
  refine ⟨s, ⟨?_, fun i k j => (hr i k.1 j).right _, fun i k j =>
    LProfile.mass_right .., ?_⟩, ?_, ?_⟩
  · intro i
    have hF (k) : Function.support ((s i).send k) ⊆ B (i,k) :=
      fun _ hx => hmem _ _ (ht i k.1 _ hx)
    refine ⟨fun k => (hF k).trans (Set.subset_iUnion (fun l => B (i,l)) k), ?_, fun {k l} h =>
      (hdj (show (i,k) ≠ (i,l) from by simpa using h)).mono (hF k) (hF l)⟩
    intro k j x hx
    apply Set.mem_iUnion.mpr
    refine ⟨k, hmem _ _ ?_⟩
    have hq := lt_of_le_of_ne ((Q i j).nonneg (x * (z (i,k))⁻¹)) (Ne.symm hx)
    exact ((P i j).shave_pos N _ hq).1.le.trans (le_add_of_nonneg_right zero_le_one)
  · intro i j h
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx'
    exact Set.disjoint_left.mp (hdj (show (i,k) ≠ (j,l) from by simp [h])) hk hl
  · intro i
    simp only [Station.total, Station.area, s, LProfile.mass_right, timesAll,
      sum_union (times_disjoint _), times_sum _ _ (fun b => (F i b).mass), he]
    simp [area]
  · intro i
    simp only [Station.tax, Station.area, Station.paid, s, LProfile.mass_right, times_paid,
      times_sum _ _ (fun b => (F i b).mass), he]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
