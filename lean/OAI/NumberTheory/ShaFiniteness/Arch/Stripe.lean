module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Stripe arithmetic

A cyclic palette divided into four long stripes, each with n cells.
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.Arch

abbrev Stripe (n : ℕ) := Fin (4*n)

namespace Stripe

variable {n : ℕ}

def stripe (i : Stripe n) : Fin 4 := (finProdFinEquiv.symm i).1

def pos (i : Stripe n) : Fin n := (finProdFinEquiv.symm i).2

def walk (i : Stripe n) (d : ℕ) : Stripe n :=
  ⟨(i.val + d) % (4*n), Nat.mod_lt _ (Fin.pos i)⟩

def low (n b : ℕ) : Finset (Stripe n) := {i | i.pos.val < b}

lemma mem_low {i : Stripe n} {b} : i ∈ low n b ↔ i.pos.val < b := by simp [low]

lemma card_low {b} (hb : b ≤ n) : (low n b).card = 4*b := by
  let e : (Fin 4 × Fin b) ≃ low n b :=
    { toFun := fun x => ⟨finProdFinEquiv (x.1, x.2.castLE hb), by
        simp only [mem_low, pos, Equiv.symm_apply_apply]; exact x.2.isLt⟩
      invFun := fun x => (x.val.stripe, ⟨_, mem_low.mp x.property⟩)
      left_inv := by intro x; simp [stripe,pos]
      right_inv := by
        intro x; ext; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply x.val) }
  simpa using Fintype.card_congr e.symm

variable {i j k : Stripe n} {d e : ℕ}

lemma walk_zero (i : Stripe n) : i.walk 0 = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

lemma walk_add (i : Stripe n) (d e : ℕ) : i.walk (d+e) = (i.walk d).walk e :=
  Fin.ext (by simp [walk, Nat.add_assoc])

lemma walk_cancel (h : i.walk d = j.walk d) : i = j := by
  let c : Stripe n := ⟨_, Nat.mod_lt d (Fin.pos i)⟩
  have plus (i : Stripe n) : i + c = i.walk d := Fin.ext (Nat.add_mod_mod ..)
  exact add_right_cancel ((plus i).trans (h.trans (plus j).symm))

private lemma bridge (i : Stripe n) (d : ℕ) (h : i.pos.val + d < n) :
    i.walk d = finProdFinEquiv (i.stripe, (⟨_,h⟩ : Fin n)) := by
  apply Fin.ext
  change (_ + _) % _ = _
  rw [← Nat.mod_eq_of_lt (finProdFinEquiv _).isLt]
  congr 1
  have e : i.pos.val + n * i.stripe.val = i.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  rw [← e, Nat.add_right_comm]
  rfl

lemma forward (e : i.walk d = j) (h : i.pos.val + d < n) :
    i.stripe = j.stripe ∧ j.pos.val = i.pos.val + d := by
  rw [← e, bridge i d h]
  simp [stripe,pos]

lemma backward (e : i.walk d = j) (h : d ≤ j.pos.val) : i.stripe = j.stripe := by
  let p : Fin n := ⟨j.pos.val - d, by omega⟩
  have ei : i = finProdFinEquiv (j.stripe,p) := by
    apply walk_cancel (d := d)
    rw [e, bridge]
    · apply finProdFinEquiv.symm.injective
      simp [stripe,pos,p]; exact Fin.ext (Nat.sub_add_cancel h).symm
    · simp only [pos, Equiv.symm_apply_apply, p]
      exact (Nat.sub_add_cancel h).trans_lt j.pos.isLt
  rw [ei]; simp [stripe]

lemma nowrap (e : i.walk d = j) (h : d ≤ 2*n) (hs : i.stripe = j.stripe) :
    i.pos.val + d < n := by
  have ei : i.pos.val + n * i.stripe.val = i.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  have ej : j.pos.val + n * j.stripe.val = j.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
  rw [hs] at ei
  have e' : (i.val + d) % (4*n) = j.val := congrArg Fin.val e
  rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt (by omega)] at e'
  split at e' <;> omega

lemma together (hd : d ≤ n) (he : e ≤ n)
    (hij : i.walk d = j) (hjk : j.walk e = k) :
    i.stripe = k.stripe ↔ i.stripe = j.stripe ∧ j.stripe = k.stripe := by
  refine ⟨fun h => ?_, fun p => p.1.trans p.2⟩
  have hlo := nowrap (d := d+e) (by rw [walk_add,hij,hjk]) (by omega) h
  have hs := (forward hij (by omega)).1
  exact ⟨hs, hs.symm.trans h⟩

end Stripe
end OAI.NumberTheory.ShaFiniteness.Arch
