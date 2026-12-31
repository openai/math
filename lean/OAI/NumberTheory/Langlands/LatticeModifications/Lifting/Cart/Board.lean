module

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Truncated weighted dictionaries

A rational column extends through a given weight if left multiplication
has uniform rational matrix in these groups (`tint`). We take mixed words
on mutually commuting alphabets to build such a dictionary, with alphabet
sizes ≤ 2^w where w is weight. For arbitrarily large d through weight d,
all columns fit in 2d bits, including their group label.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open scoped Classical

variable {Δ : Type} [Ring Δ]

abbrev Letter (d : ℕ) := Fin (2 ^ (2*d))

/-- A dictionary of grouped columns for constructing flags. -/
structure Board (Δ : Type) [Ring Δ] (d : ℕ) where
  col : ℕ → Letter d → Δ
  alive : ∃ s, col 0 s = 1

variable {d : ℕ}

namespace Board
variable [Algebra ℚ Δ]

/-- Multiplication on the dictionary with a uniform matrix column. -/
def tint (r : Board Δ d) (w : ℕ) : Submodule ℚ Δ where
  carrier := {x | ∀ s, ∃ v : Letter d → ℚ, ∀ b, b+w ≤ d →
    ∑ t, v t • r.col (b+w) t = x * r.col b s}
  zero_mem' s := ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy s
    obtain ⟨u,hu⟩ := hx s
    obtain ⟨v,hv⟩ := hy s
    refine ⟨fun t => u t + v t, fun b h => ?_⟩
    simp only [add_smul, Finset.sum_add_distrib, hu b h,hv b h,add_mul]
  smul_mem' := by
    intro q x hx s
    obtain ⟨u,hu⟩ := hx s
    refine ⟨fun t => q * u t, fun b h => ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, hu b h, smul_mul_assoc]

theorem one (r : Board Δ d) : 1 ∈ r.tint 0 :=
  fun s => ⟨fun t => if t = s then 1 else 0, by simp [ite_smul]⟩

end Board

structure Tray (Δ : Type) [Ring Δ] (I : Type) where
  alpha : I → Type
  [fin : ∀ i, Fintype (alpha i)]
  w : I → ℕ
  pos : ∀ i, 0 < w i
  card : ∀ i, Fintype.card (alpha i) ≤ 2 ^ w i
  a : ∀ i, alpha i → Δ
  comm : ∀ {i j}, i ≠ j → ∀ x y, Commute (a i x) (a j y)

attribute [instance] Tray.fin

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

end
end

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Tray
open scoped Classical

variable {Δ : Type} [Ring Δ] {I : Type} [Fintype I] (r : Tray Δ I) {d : ℕ}

abbrev Word := ∀ i, List (r.alpha i)

def weight (x : r.Word) : ℕ := ∑ i, r.w i * (x i).length

abbrev val (x : r.Word) (i : I) : Δ := ((x i).map (r.a i)).prod

omit [Fintype I] in
theorem val_comm (x : r.Word) {a : Δ} (i) (h : ∀ b, Commute a (r.a i b)) :
    Commute a (r.val x i) :=
  Commute.list_prod_right _ _ (by simpa only [List.mem_map, forall_exists_index,
    and_imp] using fun _ b _ e => e ▸ h b)

def eval (x : r.Word) : Δ := Finset.univ.noncommProd (r.val x) (by
  intro i _ j _ h
  exact r.val_comm _ _ fun b => (r.val_comm _ _ fun c => r.comm h.symm b c).symm)

theorem eval_comm (x : r.Word) {a : Δ} (h : ∀ i b, Commute a (r.a i b)) :
    Commute a (r.eval x) :=
  Finset.noncommProd_commute _ _ _ _ fun i _ => r.val_comm _ _ (h i)

theorem blank : ∃ x, r.weight x = 0 ∧ r.eval x = 1 := by
  refine ⟨fun _ => [],by simp [weight],?_⟩
  erw [eval,Finset.noncommProd_eq_pow_card _ _ _ 1 (by simp [val]), one_pow]

set_option backward.isDefEq.respectTransparency.types false in
theorem step (x : r.Word) (i) (a : r.alpha i) :
    ∃ y, r.weight y = r.weight x + r.w i ∧ r.eval y = r.a i a * r.eval x := by
  let y := Function.update x i (a :: x i)
  refine ⟨y,?_,?_⟩
  · unfold weight
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    conv => rhs; rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_assoc]
    refine congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) ?_
    · rw [show y j = x j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
    · simp [y,mul_add]
  · rw [eval,eval, ← Finset.mul_noncommProd_erase _ (Finset.mem_univ i)]
    conv => rhs; rw [← Finset.mul_noncommProd_erase _ (Finset.mem_univ i), ← mul_assoc]
    refine congrArg₂ _ (by simp [val,y]) ?_
    refine Finset.noncommProd_congr rfl (fun j hj => ?_) _
    simp [val,y,Finset.ne_of_mem_erase hj]

theorem room (k m : ℕ) : ∃ d ≥ k, (d+1)^m ≤ 2^d := by
  let n := 2*m+k
  refine ⟨2^(n+n)-1, ?_,?_⟩
  · have := Nat.lt_two_pow_self (n:=n+n)
    omega
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)), ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_add]
  have h : (n+n)*m < 2^n * 2^n := by
    rw [← two_mul, mul_comm 2, mul_assoc]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self
      (lt_of_le_of_lt (by omega : 2*m ≤ n) Nat.lt_two_pow_self)
  omega

abbrev Lens (d : ℕ) := {l : I → Fin (d+1) // ∑ i, r.w i * (l i).val ≤ d}

abbrev Code (d : ℕ) :=
  Σ l : r.Lens d, ∀ i, List.Vector (r.alpha i) (l.val i).val

theorem code_card (h : (d+1)^Fintype.card I ≤ 2^d) :
    Fintype.card (r.Code d) ≤ Fintype.card (Letter d) := by
  rw [Fintype.card_sigma,Fintype.card_fin,two_mul,pow_add]
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2^d) fun l _ => ?_) ?_
  · rw [Fintype.card_pi]
    apply le_trans _ (Nat.pow_le_pow_right (by decide) l.property)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
    rw [pow_mul]
    simpa using Nat.pow_le_pow_left (r.card i) (l.val i).val
  · rw [Finset.sum_const, Finset.card_univ,smul_eq_mul]
    apply Nat.mul_le_mul_right
    apply le_trans (Fintype.card_subtype_le _)
    simpa using h

def decode (l : r.Code d) : r.Word := fun i => (l.2 i).toList

theorem decode_surj (x : r.Word) (h : r.weight x ≤ d) :
    ∃ c : r.Code d, r.decode c = x := by
  have hn (i : I) : (x i).length ≤ d := by
    calc
      _ ≤ r.w i * (x i).length := Nat.le_mul_of_pos_left _ (r.pos i)
      _ ≤ r.weight x := Finset.single_le_sum (f := fun j => r.w j * (x j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ _ := h
  let l : r.Lens d := ⟨fun i => ⟨_,Nat.lt_succ_of_le (hn i)⟩,h⟩
  exact ⟨⟨l,fun i => ⟨x i,rfl⟩⟩,rfl⟩

theorem pad (h : (d+1)^Fintype.card I ≤ 2^d) :
    ∃ f : Letter d → r.Word, ∀ x, r.weight x ≤ d → ∃ s, f s = x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (r.code_card h)
  have : Nonempty (r.Code d) := by
    obtain ⟨x,hx,_⟩ := r.blank
    exact ⟨(r.decode_surj x (by omega)).choose⟩
  obtain ⟨p,hp⟩ := e.injective.hasLeftInverse
  refine ⟨fun s => r.decode (p s), fun x hx => ?_⟩
  obtain ⟨c,rfl⟩ := r.decode_surj x hx
  exact ⟨e c, congrArg _ (hp c)⟩

public theorem board [Algebra ℚ Δ] (k : ℕ) :
    ∃ d ≥ k, ∃ t : Board Δ d,
    (∀ i a, r.a i a ∈ t.tint (r.w i)) ∧
    (∀ z, (∀ i a, Commute z (r.a i a)) → ∀ b s, Commute z (t.col b s)) := by
  obtain ⟨d,dk,h⟩ := room k (Fintype.card I)
  obtain ⟨f,hf⟩ := r.pad h
  let t : Board Δ d := {
    col := fun b s => if r.weight (f s) = b then r.eval (f s) else 0
    alive := by
      obtain ⟨x,hx,hx'⟩ := r.blank
      obtain ⟨s,rfl⟩ := hf x (by omega)
      exact ⟨s, by simp [hx,hx']⟩
  }
  refine ⟨d,dk,t,fun i a s => ?_, fun z hz b s => ?_⟩
  · obtain ⟨y,hy,ey⟩ := r.step (f s) i a
    by_cases h : r.weight y ≤ d
    · obtain ⟨q,rfl⟩ := hf y h
      exact ⟨fun p => if p = q then 1 else 0, by intro b hb; simp [ite_smul]; simp [t,hy,ey]⟩
    · refine ⟨0,fun b hb => ?_⟩
      simp [t,show r.weight (f s) ≠ b by omega]
  · dsimp only [t]
    split
    · exact r.eval_comm _ hz
    · exact Commute.zero_right z

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart.Tray
