module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Stock
public import OAI.NumberTheory.RankCircuits.XL.Sys.Diamond

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open Auto Filter
open scoped Topology

def dress (Q : Finset Primes) (d : ℕ) (L : Level) : Level :=
  fun q => if q ∈ Q then cut q d else L q

abbrev rim (Q : Finset Primes) (L : Level) : Level := dress Q 1 L

variable {Q : Finset Primes} {q p : Primes} {d : ℕ} {L : Level}

@[simp] lemma dress_in (hq : q ∈ Q) : dress Q d L q = cut q d := ite_eq_left hq
@[simp] lemma dress_out (hq : q ∉ Q) : dress Q d L q = L q := ite_eq_right hq
@[simp] lemma rim_in (hq : q ∈ Q) : rim Q L q = flag q 1 := (dress_in hq).trans (cut_self _)
@[simp] lemma rim_out (hq : q ∉ Q) : rim Q L q = L q := dress_out hq

lemma dress_stock (h : Stock L) : Stock (dress Q d L) := by
  refine ⟨⟨fun q => ?_, ?_⟩, fun q => ?_⟩
  · by_cases hq : q ∈ Q
    · rw [dress_in hq]; exact open_cut ..
    rw [dress_out hq]; exact h.good.isOpen _
  · have : ∀ᶠ q in cofinite, q ∉ Q := Q.finite_toSet.eventually_cofinite_notMem
    filter_upwards [this, h.good.eventually_top] with q hq e
    exact (dress_out hq).trans e
  · by_cases hq : q ∈ Q
    · rw [dress_in hq]; exact center_le_cut ..
    rw [dress_out hq]; exact h.central _

lemma dress_le : dress Q d L ≤ rim Q L := by
  intro q
  by_cases hq : q ∈ Q
  · rw [dress_in hq, rim_in hq]; exact cut_le ..
  rw [dress_out hq, rim_out hq]

lemma rim_le (h : ∀ q ∈ Q, L q = ⊤) : rim Q L ≤ L := by
  intro q
  by_cases hq : q ∈ Q
  · rw [h _ hq]; exact le_top
  rw [rim_out hq]

lemma dress_set (hp : p ∉ Q) (U) :
    dress Q d (L.set p U) = (dress Q d L).set p U := by
  funext q
  rcases eq_or_ne q p with rfl | qp
  · simp [hp]
  simp [qp, dress]

lemma dress_blank (hp : p ∉ Q) : dress Q d (blank p L) = blank p (dress Q d L) := dress_set hp _

lemma rim_erase (L) (hq : q ∈ Q) :
    rim Q L = (rim (Q.erase q) L).set q (flag q 1) := by
  funext k
  rcases eq_or_ne k q with rfl | nk
  · rw [Level.set_self, rim_in hq]
  simp [nk, rim, dress]

lemma rim_empty (L) : rim ∅ L = L := funext fun _ => rim_out (Finset.notMem_empty _)

lemma dressed_erase {U : Finset Primes} (hq : q ∈ U) (nq : q ∉ Q) :
    dress Q d (rim U L) = (dress Q d (rim (U.erase q) L)).set q (flag q 1) := by
  rw [rim_erase _ hq, dress_set nq]

section
variable {X : Type*} [MulAction GA X] {x : X}

lemma dressed_cut (hx : Fixed (dress Q d L) x) (hq : q ∈ Q) :
    Stable q (cut q d) x := dress_in (L := L) hq ▸ hx q

lemma rim_iw (hx : Fixed (rim Q L) x) (hq : q ∈ Q) :
    Stable q (flag q 1) x := rim_in (L := L) hq ▸ hx q

lemma dressed_shift (hx : Fixed (dress Q d L) x) (hq : q ∈ Q) :
    Fixed (dress Q d L) (jewel q • x) := by
  intro k
  rcases eq_or_ne k q with rfl | nk
  · rw [dress_in hq]; exact cut_move (dressed_cut hx hq) (diamond_mem _)
  exact (hx k).away nk (kin _ _)

lemma dressed_pow (hx : Fixed (dress Q d L) x) (hq : q ∈ Q) (hd : d ∣ q.val - 1) :
    jewel q ^ d • x = x := cut_power (dressed_cut hx hq) hd

lemma rim_jewel (hx : Fixed (rim Q L) x) (hq : q ∈ Q) :
    jewel q • x = x := rim_iw hx hq _ (diamond_mem _)

lemma undress (ord : ∀ q, orderOf (gem q) = q.val - 1)
    (hd : ∀ q ∈ Q, d ∣ q.val - 1) (hx : Fixed (dress Q d L) x)
    (j : ∀ q ∈ Q, jewel q • x = x) :
    Fixed (rim Q L) x := by
  intro q
  by_cases hq : q ∈ Q
  · rw [rim_in hq]
    exact cut_restore (dressed_cut hx hq) (hd q hq) (ord q) (j q hq)
  rw [rim_out hq, ← dress_out (L := L) (d := d) hq]
  exact hx q
