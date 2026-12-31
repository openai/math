module

public import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Offer arrays and the envelope criterion

Offers indexed by anchors, which precede zoom. Compare P4
`force:env`, `box:offers`, `height:data`.

`Envelope` says least upper bound modulo negligible length (and
arbitrarily good approximation). Works also when total length is vast.

This language for **provenance** is also meant to handle changing sets
of anchors and changing offers by per-sample errors (`Refines`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

variable {I : Type}

/-- Units of measure. -/
structure Micro (U : UFrame I) where
  unit : I → ℝ
  mass : I → ℝ
  unit_pos (i : I) : 0 < unit i
  mass_pos (i : I) : 0 < mass i

variable {U : UFrame I}

namespace Micro
variable {X : I → Type*} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)]

/-- Below modulo negligible length. -/
def Below (m : Micro U) (A B : ∀ i, X i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, gap (A i) (B i) ≤ ε * m.unit i

variable {m : Micro U} {A B C : ∀ i, X i}

lemma Below.of_le (h : ∀ᶠ i in U.f, A i ≤ B i) : m.Below A B := by
  intro ε hε
  filter_upwards [h] with i hi
  rw [gap_eq_zero.mpr hi]
  exact mul_nonneg hε.le (m.unit_pos i).le

lemma Below.trans (h : m.Below A B) (k : m.Below B C) : m.Below A C := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  exact (gap_triangle ..).trans ((add_le_add hi ki).trans (by rw [← add_mul, add_halves]))

end Micro

/-- Offers at zoom scale. -/
structure Offers (m : Micro U) (X : I → Type*) where
  Pose : I → Type
  Region : Type
  band : Region → ∀ i, Set (Pose i)
  offer : ∀ i, Pose i → X i

namespace Offers

open Combinatorics.Langlands

variable {m : Micro U} {X : I → Type*} [∀ i, Lattice (X i)] [∀ i, Ranked (X i)]
  [∀ i, OrderBot (X i)] (p : Offers m X)

abbrev Array := ∀ i, Finset (p.Pose i)

/-- Tiered, bounded budget array. -/
def Sparse (s : p.Array) : Prop :=
  ∃ t K, ∀ᶠ i in U.f, (∀ x ∈ s i, x ∈ p.band t i) ∧
    (s i).card * m.mass i ≤ K * m.unit i

def join (s : p.Array) (i : I) : X i := (s i).sup (p.offer i)

def Covers (B : ∀ i, X i) : Prop :=
  ∀ s, p.Sparse s → m.Below (p.join s) B

def Approaches (B : ∀ i, X i) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s, p.Sparse s ∧
    ∀ᶠ i in U.f, gap (B i) (p.join s i) ≤ ε * m.unit i

/-- Witness the join of all sparse offers. -/
structure Envelope (B : ∀ i, X i) : Prop where
  covers : p.Covers B
  approaches : p.Approaches B

/-- Each offer of p is within per-sample error of lying under an offer
of q. This handles both reindexing and per-sample approximation. -/
def Refines (q : Offers m X) : Prop :=
  ∀ t (ε : ℝ), 0 < ε → ∃ z, ∀ᶠ i in U.f,
    ∀ x ∈ p.band t i, ∃ y ∈ q.band z i, gap (p.offer i x) (q.offer i y) ≤ ε * m.mass i

variable {p} {A B : ∀ i, X i}

lemma Envelope.congr (h : p.Envelope A) (ab : m.Below A B) (ba : m.Below B A) :
    p.Envelope B where
  covers s v := (h.covers s v).trans ab
  approaches ε hε := by
    obtain ⟨s, v, e⟩ := h.approaches _ (half_pos hε)
    refine ⟨s, v, ?_⟩
    filter_upwards [ba _ (half_pos hε), e] with i a b
    exact (gap_triangle ..).trans ((add_le_add a b).trans (by rw [← add_mul, add_halves]))

lemma Envelope.least (h : p.Envelope A) (b : p.Covers B) : m.Below A B := by
  intro ε hε
  obtain ⟨s, v, e⟩ := h.approaches _ (half_pos hε)
  filter_upwards [e, b s v _ (half_pos hε)] with i a c
  exact (gap_triangle ..).trans ((add_le_add a c).trans (by rw [← add_mul, add_halves]))

variable {q : Offers m X}

lemma Refines.sparse (pq : p.Refines q) {s : p.Array} (hs : p.Sparse s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ l, q.Sparse l ∧
      ∀ᶠ i in U.f, gap (p.join s i) (q.join l i) ≤ ε * m.unit i := by
  classical
  obtain ⟨t, K, hs⟩ := hs
  let H := max K 1
  have hH : 0 < H := zero_lt_one.trans_le (le_max_right ..)
  obtain ⟨z, hz⟩ := pq t _ (div_pos he hH)
  let R (i) (l : Finset (q.Pose i)) :=
    ((∀ y ∈ l, y ∈ q.band z i) ∧ l.card * m.mass i ≤ K * m.unit i) ∧
    gap (p.join s i) (l.sup (q.offer i)) ≤ ε * m.unit i
  suffices h : ∀ᶠ i in U.f, ∃ l, R i l by
    let l : q.Array := fun i => if a : ∃ l, R i l then a.choose else ∅
    have e : ∀ᶠ i in U.f, R i (l i) := by
      filter_upwards [h] with i hi
      simp only [l, dite_eq_left hi]
      exact hi.choose_spec
    exact ⟨l, ⟨z, K, e.mono fun _ r => r.1⟩, e.mono fun _ r => r.2⟩
  filter_upwards [hs, hz] with i a b
  choose y hy ye using fun x : {x // x ∈ s i} => b x.val (a.1 _ x.property)
  let l := (s i).attach.image y
  refine ⟨l, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact hy x
  · have hc : l.card ≤ (s i).card := by
      exact Finset.card_image_le.trans (le_of_eq Finset.card_attach)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (m.mass_pos i).le).trans a.2
  · have h1 : gap (p.join s i) (l.sup (q.offer i)) ≤
        ∑ _x ∈ s i, ε / H * m.mass i := by
      refine (gap_sup_left ..).trans <| Finset.sum_le_sum fun x hx => ?_
      have hi : y ⟨x, hx⟩ ∈ l := Finset.mem_image_of_mem _ (Finset.mem_attach ..)
      exact (gap_anti_right (Finset.le_sup hi) _).trans (ye ⟨x, hx⟩)
    refine h1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    calc
      _ ≤ ε / H * (H * m.unit i) := mul_le_mul_of_nonneg_left
          (a.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (m.unit_pos i).le))
          (div_pos he hH).le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hH.ne']

lemma Refines.covers (pq : p.Refines q) (h : q.Covers B) : p.Covers B := by
  intro s hs ε he
  obtain ⟨l, v, e⟩ := pq.sparse hs (half_pos he)
  filter_upwards [e, h l v _ (half_pos he)] with i a b
  exact (gap_triangle ..).trans ((add_le_add a b).trans (by rw [← add_mul, add_halves]))

lemma Refines.approaches (pq : p.Refines q) (h : p.Approaches B) : q.Approaches B := by
  intro ε he
  obtain ⟨s, hs, e⟩ := h _ (half_pos he)
  obtain ⟨l, v, g⟩ := pq.sparse hs (half_pos he)
  refine ⟨l, v, ?_⟩
  filter_upwards [e, g] with i a b
  exact (gap_triangle ..).trans ((add_le_add a b).trans (by rw [← add_mul, add_halves]))

/-- Thus reindexing the offers by either of two cofinal systems of
regions, or changing offers by uniform per-sample errors o(mass)
on each region, does not affect the envelope. -/
theorem Envelope.transport (h : p.Envelope B) (pq : p.Refines q) (qp : q.Refines p) :
    q.Envelope B :=
  ⟨qp.covers h.covers, pq.approaches h.approaches⟩

end Offers
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
