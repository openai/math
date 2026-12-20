module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Cadence
public import OAI.NumberTheory.RankCircuits.XL.Iw.Spark
public import OAI.NumberTheory.RankCircuits.XL.Iw.Pack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable {a b : Multiset (Option ι)}

/-- M', place for finite lifts. -/
def dock (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Submodule ℤ_[p] H :=
  M ⊓ vault D (n+1) n

/-- Multiples from M'. -/
def shelf (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) (m : ℕ) : Submodule ℤ_[p] H :=
  (dock D n M).map (((p.val ^ m : ℕ) : End ℤ_[p] H))

lemma mem_shelf : x ∈ shelf D n M m ↔ ∃ v ∈ dock D n M, p.val ^ m • v = x := by
  simp only [shelf, Submodule.mem_map, End.natCast_apply]

lemma shelf_le : shelf D n M m ≤ dock D n M := by
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact (dock D n M).nsmul_mem hv _

lemma shelf_anti : Antitone (shelf D n M) := by
  rintro k j h x hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact mem_shelf.mpr ⟨_, (dock D n M).nsmul_mem hv (p.val ^ d), by rw [pow_add, mul_smul]⟩

lemma shelf_lift (hx : x ∈ shelf D n M (m+1)) :
    ∃ y ∈ shelf D n M m, p.val • y = x := by
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact ⟨_, mem_shelf.mpr ⟨v, hv, rfl⟩, by rw [pow_succ', mul_smul]⟩

lemma shelf_top (hx : x ∈ shelf D n M n) : p.val • x = 0 := by
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  rw [← mul_smul, ← pow_succ']
  exact hv.2.1

variable [Fintype ι]

def corner (p : Primes) (ι : Type) [Fintype ι] (n : ℕ) : Multiset (Option ι) :=
  pack (Option.elim · 0 (fun _ => p.val ^ n - 1))

lemma le_corner [DecidableEq ι] :
    a ≤ corner p ι n ↔ none ∉ a ∧ ∀ i, a.count (some i) < p.val ^ n := by
  have hp := pow_pos p.property.pos n
  rw [Multiset.le_iff_count, Option.forall]
  simp only [corner, count_pack, Option.elim_none, Option.elim_some, nonpos_iff_eq_zero,
    Multiset.count_eq_zero]
  exact and_congr_right fun _ => forall_congr' fun _ => by omega

lemma small_corner (ha : none ∉ a) (hd : a.card ≤ n) : a ≤ corner p ι n := by
  classical
  exact le_corner.mpr ⟨ha, fun _ =>
    lt_of_le_of_lt ((Multiset.count_le_card _ _).trans hd) (p_large _ _)⟩

/-- Leading coordinates not involving p, if nonzero, are below the corner. -/
lemma Grade.corner_bound (gr : Grade D) (per : Period D n x) (h : Cool D n (p.val • x))
    (ha : none ∉ a) (hx : Cool D (a.card+1) x) (ne : ink D a x ≠ 0) :
    a ≤ corner p ι n := by
  classical
  refine le_corner.mpr ⟨ha, fun i => ?_⟩
  by_contra! high
  apply ne
  refine gr.erases hx ?_ (Multiset.le_count_iff_replicate_le.mp high) le_rfl
  rw [ink_replicate, letter_some, ← h.slight i, per i, sub_self]

structure Loft (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Prop where
  grade : Grade D
  cadence : Cadence D
  holds : Holds D M
  reach : ∀ x ∈ M, Cool D 1 x →
    ∃ y ∈ shelf D n M n, ∃ l : List (Option ι),
      (l : Multiset (Option ι)) = corner p ι n ∧ word D l y = x

namespace Loft

variable (h : Loft D n M)
include h

lemma holds_dock : Holds D (dock D n M) := h.holds.inf h.cadence.holds

lemma holds_shelf : Holds D (shelf D n M m) := by
  intro i x hx
  obtain ⟨v, hv, rfl⟩ := mem_shelf.mp hx
  exact mem_shelf.mpr ⟨_, h.holds_dock i hv, (map_nsmul ..).symm⟩

lemma finite_depth (hx : x ∈ dock D n M) : ∃ d, Cool D d x := by
  obtain ⟨d, hd⟩ := h.cadence.bound (n+1) n
  exact ⟨_, hd x hx.2⟩

lemma top_bound (hx : x ∈ shelf D n M n) (hc : Cool D (a.card+1) x)
    (hne : ink D a x ≠ 0) : a ≤ corner p ι n := by
  have z := shelf_top hx
  refine h.grade.corner_bound (shelf_le hx).2.2 (by rw [z]; exact cool_zero _ _) ?_ hc hne
  intro hm
  obtain ⟨a', rfl⟩ := peel_mem hm
  rw [h.grade.peel_p hc a' (by simp), z, map_zero] at hne
  contradiction

lemma top_spark (hx : x ∈ shelf D n M n) : Spark D (corner p ι n) x := by
  have hc : Cool D ((corner p ι n).card + 1) x := by
    apply h.grade.descend (h.finite_depth (shelf_le hx))
    intro a ha hc
    by_contra ne
    have := Multiset.card_le_card (h.top_bound hx hc ne)
    omega
  refine ⟨hc, ?_⟩
  intro b hb ne
  by_contra nz
  exact ne (Multiset.eq_of_le_of_card_le (h.top_bound hx (by rwa [hb]) nz) hb.ge)

lemma root (ha : a ≤ corner p ι n) (xm : x ∈ M) (hx : Cool D 1 x) :
    ∃ y ∈ shelf D n M n, Spark D a y ∧ ink D a y = x := by
  obtain ⟨y, ym, l, hl, e⟩ := h.reach x xm hx
  have ys := h.top_spark ym
  obtain ⟨b, hb⟩ := exists_add_of_le ha
  rw [hb] at ys hl
  refine ⟨ink D b y, h.holds_shelf.tint ym b, ys.lower h.grade, ?_⟩
  rw [h.grade.fuse ys.cool a b (by simp), ← h.grade.agree ys.cool _ _ hl le_rfl, e]

end Loft

end OAI.NumberTheory.RankCircuits.XL.Iw
