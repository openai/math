module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Bin
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

section

variable {R : Type} [Semiring R] [Fintype κ]

lemma prod_sum_ofFn (t : Fin n → κ → R) :
    (List.ofFn (fun i => ∑ k, t i k)).prod =
      ∑ a : Fin n → κ, (List.ofFn (fun i => t i (a i))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => κ)).sum_comp
      (fun a => (List.ofFn (fun i => t i (a i))).prod), Fintype.sum_prod_type]
    simp only [List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ]
    rw [ih (fun i => t i.succ), Finset.sum_mul]
    simp only [Finset.mul_sum]

lemma prod_sum_ordered [Fintype ι] [DecidableEq ι] (t : ι → κ → R)
    (s : List ι) (hn : s.Nodup) (hs : ∀ i, i ∈ s) :
    (s.map (fun i => ∑ k, t i k)).prod =
      ∑ a : ι → κ, (s.map (fun i => t i (a i))).prod := by
  let e := Equiv.ofBijective s.get
    ⟨fun _ _ h => hn.get_inj_iff.mp h, fun i => List.mem_iff_get.mp (hs i)⟩
  have he (f : ι → R) : s.map f = List.ofFn (fun i => f (e i)) := by
    have : List.ofFn e = s := List.ofFn_get s
    exact (congrArg (List.map f) this.symm).trans (List.map_ofFn ..)
  simp only [he]
  rw [prod_sum_ofFn (fun i => t (e i))]
  symm
  exact (e.symm.arrowCongr (Equiv.refl κ)).sum_comp
    (fun a => (List.ofFn (fun i => t (e i) (a i))).prod)

end

/-- Stretch a list to repeat each letter k times. -/
def stretch (s : List ι) (k : ℕ) : List (Option ι) :=
  s.flatMap fun i => List.replicate k (some i)

lemma stretch_count [BEq (Option ι)] [LawfulBEq (Option ι)] (s : List ι) (k) (a) :
    (stretch s k).count a = (s.map some).count a * k := by
  induction s with
  | nil => simp [stretch]
  | cons i s ih =>
    rw [stretch, List.flatMap_cons, ← stretch, List.count_append, ih,
      List.map_cons, List.count_cons, List.count_replicate]
    by_cases h : some i = a
    · subst a; simp [add_mul, add_comm]
    · simp [h]

def wash (D : ι → End ℤ_[p] H) (n : ℕ) (s : List ι) : End ℤ_[p] H :=
  (s.map fun i => ∑ k : Fin (p.val ^ n), (D i + 1) ^ k.val).prod

lemma wash_stretch (hx : p.val • x = 0) (n) (s) :
    wash D n s x = word D (stretch s (p.val ^ n - 1)) x := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [stretch, List.flatMap_cons, ← stretch, word_append, word_replicate, letter_some,
      End.mul_apply, ← ih, wash, List.map_cons, List.prod_cons, ← wash, End.mul_apply,
      LinearMap.sum_apply]
    rw [Fin.sum_univ_eq_sum_range (f := fun k => ((D i + 1) ^ k) (wash D n s x))]
    exact addone_sum_prime (by rw [← map_nsmul, hx, map_zero]) (D i) n

end OAI.NumberTheory.RankCircuits.XL.Iw
