module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Tilt
public import OAI.NumberTheory.RankCircuits.XL.Iw.Pack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}
  {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}

/-- Growth input, including depth and periodicity consequences. -/
structure Thin (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (t : ℕ) : Prop where
  grade : Grade D
  depth : ∀ x, ∃ d, Cool D d x
  holds : Holds D E
  tor : ∀ x ∈ E, p.val • x = 0
  finite : ∀ d, {x | x ∈ E ∧ Cool D d x}.Finite
  small : ∀ s : Finset H, (∀ x ∈ s, x ∈ E ∧ Cool D (2*t) x) → s.card < p.val ^ (t*t)

lemma crosses (p : Primes) (hp : 3 ≤ p.val) (C : ℕ) :
    ∃ m : ℕ, C * p.val * (m+2)^C < p.val ^ m := by
  let j := 2*C + 2
  let k := j + j
  let m := p.val ^ k
  have hm : 0 < m := pow_pos p.property.pos _
  have inc : m + 2 ≤ p.val ^ (k+1) := by
    rw [pow_succ]
    change m + 2 ≤ m * _
    exact le_trans (show m+2 ≤ m*3 by omega) (Nat.mul_le_mul_left _ hp)
  have cost : C+1 + (k+1)*C ≤ m := calc
    _ ≤ j*j := by dsimp [k, j]; nlinarith
    _ ≤ m := by
      rw [show m = p.val ^ j * p.val ^ j from pow_add ..]
      exact Nat.mul_le_mul (p_large _ _).le (p_large _ _).le
  refine ⟨m, ?_⟩
  have cp : C * p.val < p.val ^ (C+1) := by
    rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_right (p_large p _) p.property.pos
  calc
    _ < p.val ^ (C+1) * (m+2)^C := Nat.mul_lt_mul_of_pos_right cp (by positivity)
    _ ≤ p.val ^ (C+1) * (p.val ^ (k+1))^C := by gcongr
    _ ≤ _ := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right p.property.pos cost

lemma Spin.thin (s : Spin W) (hp : 3 ≤ p.val) (holds : Holds (kPieces W) E)
    (tor : ∀ x ∈ E, p.val • x = 0) (C : ℕ)
    (bound : ∀ (m : ℕ) (u : Finset H), (∀ x ∈ u, x ∈ E ∧ FixedBall W (m+2) x) →
      u.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C)) :
    ∃ t, Thin (kPieces W) E t := by
  have bd (m d : ℕ) (hd : d ≤ p.val ^ m) (u : Finset H)
      (hu : ∀ x ∈ u, x ∈ E ∧ Cool (kPieces W) d x) :
      u.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C) := by
    apply bound
    intro x hx
    obtain ⟨xe, xc⟩ := hu x hx
    exact ⟨xe, (s.period hp).mp (xc.period_of (tor x xe) hd)⟩
  obtain ⟨m, hm⟩ := crosses p hp C
  refine ⟨p.val ^ m, s.grade hp, s.cool hp, holds, tor, ?_, ?_⟩
  · intro d
    by_contra hi
    obtain ⟨u, sub, card⟩ :=
      Set.Infinite.exists_subset_card_eq hi (p.val ^ (C * p.val ^ d * (d+1)^C) + 1)
    have h := bd d d (p_large _ _).le u (fun _ hx => sub hx)
    rw [card] at h
    exact Nat.not_succ_le_self _ h
  · intro u hu
    have hd : 2*p.val ^ m ≤ p.val ^ (m+1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ p.property.two_le
    refine (bd (m+1) _ hd u hu).trans_lt (Nat.pow_lt_pow_right p.property.one_lt ?_)
    rw [show C * p.val ^ (m+1) * (m+1+1)^C =
        (C * p.val * (m+2)^C) * p.val ^ m by rw [pow_succ]; ring]
    exact Nat.mul_lt_mul_of_pos_right hm (pow_pos p.property.pos _)

end OAI.NumberTheory.RankCircuits.XL.Iw
