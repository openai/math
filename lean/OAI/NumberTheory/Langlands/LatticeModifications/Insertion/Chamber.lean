module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Chunk charges: chamber combinatorics

Variant of Paper 4 §§40.5–7 (`force:insert`) and related insertions
using a sum of slightly shifted tropical metrics to identify the charge
regions. Call the summands *chunks* (`J`, in shift order). Each has finitely
many branches (*colors*, indexed by `I`).

Here is the genericity argument for identifying a charged region by its
tuple of close-to-minimal branches. In effective dimension `d`, geometry
ensures that at most `d+1` colors occur (across all chunks), while the shift
ordering forces colors of any earlier chunk to be ≤ those of any later
chunk (`Sorted`). The number of ties (count of colors in excess of one,
added over chunks) is thus at most `d`. Moreover a row paying charge must
have `d` ties even with *exact* minima. This identifies its `Chamber`. To
localize an offer change near that region one can even drop the chunks
having no tie: asking that each tied-chunk chamber color be close to minimal
suffices to force the chamber (`Chamber.unique`, `d>0`).

No geometry or topology needed in this file.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

variable {J I : Type*}

/-- Count of ties across all chunks. -/
def ties [Fintype J] (A : J → Finset I) : ℕ :=
  ∑ j, ((A j).card - 1)

/-- All colors occurring. -/
def colors [DecidableEq I] [Fintype J] (A : J → Finset I) : Finset I :=
  Finset.univ.biUnion A


/-- Chunks with ties. -/
def tied [Fintype J] (A : J → Finset I) : Finset J :=
  Finset.univ.filter fun j ↦ 1 < (A j).card

/-- Each chunk has ≥1 color; colors of earlier chunks ≤ colors of later. -/
structure Sorted [LT J] [LE I] (A : J → Finset I) : Prop where
  nonempty : ∀ j, (A j).Nonempty
  pairwise_le {j k} (h : j < k) {x y} : x ∈ A j → y ∈ A k → x ≤ y

/-- Membership in the chamber list of the given dimension. -/
structure Chamber [Fintype J] [LT J] [LE I] [DecidableEq I]
    (d : ℕ) (A : J → Finset I) : Prop extends Sorted A where
  card_le : (colors A).card ≤ d + 1
  ties_eq : ties A = d

variable {d : ℕ} {A B : J → Finset I}

section

variable [Fintype J]

@[simp]
lemma mem_colors [DecidableEq I] (x : I) :
    x ∈ colors A ↔ ∃ j, x ∈ A j := by
  simp [colors]

@[simp]
lemma mem_tied (j : J) :
    j ∈ tied A ↔ 1 < (A j).card := by
  simp [tied]

lemma colors_mono [DecidableEq I] (h : ∀ j, A j ⊆ B j) : colors A ⊆ colors B := by
  intro x hx
  rw [mem_colors] at hx ⊢
  exact hx.imp fun j ↦ @h j x

private lemma ties_mono_aux (h : ∀ j ∈ tied A, A j ⊆ B j)
    (j : J) : (A j).card - 1 ≤ (B j).card - 1 := by
  by_cases h' : 1 < (A j).card
  · exact Nat.sub_le_sub_right (Finset.card_le_card (h j (by simpa))) _
  omega

lemma ties_mono (h : ∀ j ∈ tied A, A j ⊆ B j) : ties A ≤ ties B :=
  Finset.sum_le_sum fun j _ ↦ ties_mono_aux h j

/-- Rigidity at equal tie count. -/
lemma eq_of_ties_eq (h : ∀ j ∈ tied A, A j ⊆ B j) (e : ties A = ties B) :
    tied A = tied B ∧ ∀ j ∈ tied A, A j = B j := by
  have eq (j) : (A j).card - 1 = (B j).card - 1 := by
    by_contra hj
    apply LT.lt.ne _ e
    exact Finset.sum_lt_sum (fun i _ ↦ ties_mono_aux h i)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (ties_mono_aux h j) hj⟩
  constructor
  · ext j
    rw [mem_tied, mem_tied]
    specialize eq j; omega
  · intro j hj
    apply Finset.eq_of_subset_of_card_le (h j hj)
    rw [mem_tied] at hj
    specialize eq j; omega

lemma ties_sum_tied (A : J → Finset I) :
    ∑ j ∈ tied A, ((A j).card - 1) = ties A :=
  Finset.sum_subset (Finset.subset_univ _) (by
    intro j _ h
    rw [mem_tied] at h; omega)

lemma card_tied_le (A : J → Finset I) : (tied A).card ≤ ties A := by
  rw [← ties_sum_tied]
  simpa using Finset.sum_le_sum (s := tied A) (f := fun _ ↦ 1)
    (g := fun j ↦ (A j).card - 1) fun j hj ↦ by rw [mem_tied] at hj; omega

end

variable [LinearOrder J] [LinearOrder I]

private lemma bound {s : Finset J} (hs : s.Nonempty)
    (h : ∀ j ∈ s, (A j).Nonempty)
    (le : ∀ j ∈ s, ∀ k ∈ s, j < k → ∀ x ∈ A j, ∀ y ∈ A k, x ≤ y) :
    (∑ j ∈ s, ((A j).card - 1)) + 1 ≤ (s.biUnion A).card := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert a s l ih =>
    have ha : a ∉ s := fun e ↦ lt_irrefl _ (l a e)
    have hcard := Finset.card_pos.mpr (h a (Finset.mem_insert_self ..))
    rw [Finset.sum_insert ha, Finset.biUnion_insert]
    rcases Finset.eq_empty_or_nonempty s with rfl | hs'
    · simp [Nat.sub_add_cancel hcard]
    have ih' := ih hs' (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk ↦ le j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    have he := Finset.card_union_add_card_inter (A a) (s.biUnion A)
    have lw (x) (hx : x ∈ s.biUnion A) : ∀ y ∈ A a, x ≤ y := by
      obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
      exact le j (Finset.mem_insert_of_mem hj) a (Finset.mem_insert_self ..) (l j hj) x hx
    have : (A a ∩ s.biUnion A).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy ↦ by
        rw [Finset.mem_inter] at hx hy
        exact le_antisymm (lw _ hx.2 _ hy.1) (lw _ hy.2 _ hx.1)
    omega


variable [Fintype J]

lemma Sorted.ties_le (ha : Sorted A) (hc : (colors A).card ≤ d + 1) : ties A ≤ d := by
  cases isEmpty_or_nonempty J
  · simp [ties]
  · apply Nat.le_of_succ_le_succ
    exact (bound Finset.univ_nonempty (fun j _ ↦ ha.nonempty j)
      (fun _ _ _ _ h _ hx _ hy ↦ ha.pairwise_le h hx hy)).trans hc

/-- Make a chamber: it suffices to lower-bound the tie count. -/
lemma Sorted.chamber (ha : Sorted A) (hc : (colors A).card ≤ d + 1)
    (hl : d ≤ ties A) : Chamber d A :=
  ⟨ha, hc, le_antisymm (ha.ties_le hc) hl⟩

lemma Chamber.card_eq [Nonempty J] (ca : Chamber d A) : (colors A).card = d + 1 := by
  apply Nat.le_antisymm ca.card_le
  rw [← ca.ties_eq]
  exact bound Finset.univ_nonempty (fun j _ ↦ ca.nonempty j)
    (fun _ _ _ _ h _ hx _ hy ↦ ca.pairwise_le h hx hy)

lemma Chamber.spans (ca : Chamber d A) (hd : 0 < d) :
    (tied A).biUnion A = colors A := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ _)
  apply ca.card_le.trans
  rw [← ca.ties_eq, ← ties_sum_tied]
  apply bound _ (fun j _ ↦ ca.nonempty j)
    (fun _ _ _ _ h _ hx _ hy ↦ ca.pairwise_le h hx hy)
  rw [← ca.ties_eq, ← ties_sum_tied] at hd
  contrapose! hd
  simp [hd]


/-- Chamber forcing. If the colors of the charged (tied) chunks occur,
the whole tuple is forced. -/
lemma Chamber.unique (ca : Chamber d A) (hd : 0 < d) (hb : Sorted B)
    (hc : (colors B).card ≤ d + 1) (sub : ∀ j ∈ tied A, A j ⊆ B j) : A = B := by
  have cb : Chamber d B := hb.chamber hc (ca.ties_eq ▸ ties_mono sub)
  obtain ⟨het, he⟩ := eq_of_ties_eq sub (ca.ties_eq.trans cb.ties_eq.symm)
  have colors_eq : colors A = colors B := by
    rw [← ca.spans hd, ← cb.spans hd, ← het]
    exact Finset.biUnion_congr rfl he
  funext j
  by_cases hj : j ∈ tied A
  · exact he j hj
  let C k := A k ∪ B k
  have eu (k) (hk : k ∈ tied A) : C k = A k := by
    simp [C, he k hk]
  have sorted : ∀ i ∈ insert j (tied A), ∀ k ∈ insert j (tied A),
      i < k → ∀ x ∈ C i, ∀ y ∈ C k, x ≤ y := by
    intro i hi k hk l x hx y hy
    by_cases hi' : i ∈ tied A
    · rw [eu i hi'] at hx
      exact (Finset.mem_union.mp hy).elim (ca.pairwise_le l hx)
        (cb.pairwise_le l (sub i hi' hx))
    have hij := (Finset.mem_insert.mp hi).resolve_right hi'
    have hk' := (Finset.mem_insert.mp hk).resolve_left (hij ▸ ne_of_gt l)
    rw [eu k hk'] at hy
    exact (Finset.mem_union.mp hx).elim (fun h ↦ ca.pairwise_le l h hy)
      (fun h ↦ cb.pairwise_le l h (sub k hk' hy))
  have subs : (insert j (tied A)).biUnion C ⊆ colors B := by
    intro x hx
    obtain ⟨k, _, hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp hx with h|h
    · rw [← colors_eq]
      exact (mem_colors _).mpr ⟨k, h⟩
    · exact (mem_colors _).mpr ⟨k, h⟩
  have bd := (bound (Finset.insert_nonempty ..)
      (fun k _ ↦ (ca.nonempty k).mono Finset.subset_union_left) sorted).trans
    ((Finset.card_le_card subs).trans hc)
  have es : ∑ k ∈ tied A, ((C k).card - 1) = d := by
    rw [← ca.ties_eq, ← ties_sum_tied]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [eu k hk]
  rw [Finset.sum_insert hj, es] at bd
  change (C j).card - 1 + d + 1 ≤ d + 1 at bd
  have uc : (C j).card ≤ 1 := by omega
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
    (uc.trans (Finset.card_pos.mpr (ca.nonempty j)))).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right
      (uc.trans (Finset.card_pos.mpr (cb.nonempty j)))).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
