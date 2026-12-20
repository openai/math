module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Weight
public import OAI.NumberTheory.RankCircuits.XL.Cross.Composite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Classic
open Nat (Primes)

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {B : ℕ} {k : KA}

/-- The diagonal probes of Hecke translates. -/
def probe (B : ℕ) (k : KA) (n : ℕ) : SymH p t →ₗ[ℤ_[p]] Divs p :=
  if Rough B n then (readout k o₋ o₁).comp (HecNL n _) else 0

theorem probe_apply (B : ℕ) (k : KA) (n : ℕ) (s : SymH p t) :
    probe B k n s = if Rough B n then readout k o₋ o₁ (HecN n s) else 0 := by
  rw [probe]
  split <;> rfl

theorem probe_zero (B : ℕ) (k : KA) : probe (t := t) B k 0 = 0 :=
  LinearMap.ext fun _ => by simp [probe_apply]

theorem probe_sparse {n} (h : ¬ Rough B n) : probe (t := t) B k n = 0 := by
  rw [probe, ite_eq_right h]

theorem probe_hecke {q : Primes} (hq : B < q.val) (n : ℕ) (s : SymH p t) :
    probe B k n (Hec q s) = probe B k (q.val * n) s +
      if q.val ∣ n then q.val • probe B k (n / q.val) s else 0 := by
  simp only [probe_apply, rough_mul, and_iff_right ((rough_prime _).mpr hq),
    HecN_prime_mul, Hec_HecN]
  by_cases d : q.val ∣ n
  · simp only [ite_eq_left d, rough_div_iff hq d]
    split <;> simp
  · rw [ite_eq_right d, ite_eq_right d, add_zero, sub_zero]

private theorem lift_tile {n : ℕ} {x : Fin 4 → ℤ}
    (hx : x ∈ tiles n) (h : weight B k x s ≠ 0) :
    ∃ A : Box, Rough B A.det ∧ mark A.mat = x ∧ 2 * A.det = n := by
  obtain ⟨M,hm,rfl⟩ := support_weight h
  obtain ⟨A,rfl⟩ := box_of_mark hx
  exact ⟨A,A.clean.mp hm,rfl,mark_det A hx⟩

private theorem probe_expand_good (hp : 3 ≤ p.val) (hB : 2 ≤ B)
    (hk : Aimed k) (hs : TailSph B s)
    {m : ℕ} (hm : Rough B m) :
    probe B k m s = ∑ x ∈ tiles (2*m), Classic.sign x • weight B k x s := by
  rw [probe_apply, ite_eq_left hm]
  let f (x : Fin 4 → ℤ) :=
    if x ∈ tiles (2*m) then Classic.sign x • weight B k x s else 0
  have sum : Totals f (∑ x ∈ tiles (2*m), Classic.sign x • weight B k x s) := by
    have e := Totals.on_finset f (tiles (2*m)) (fun _ h => by
      by_contra hn
      exact h (ite_eq_right hn))
    exact e.via (fun _ => rfl) (Finset.sum_congr rfl (fun _ h => ite_eq_left h))
  apply Totals.unique _ sum
  apply (composite hp (r := two) hB hs hm k _ _ hk.left hk.right).push
    (fun A => mark A.val.mat)
  · exact fun _ _ e => Subtype.ext (Box.ext (mark_injective e))
  · rintro ⟨A,hA⟩
    have h : Clean B A.mat := A.clean.mpr (hA ▸ hm)
    dsimp only [contribution, f]
    rw [link_mark, hA, weight_mark h]
    split
    · rfl
    · exact zero_smul _ _
  · intro x hx
    dsimp only [f] at hx
    split at hx
    · obtain ⟨A,_,e,d⟩ := lift_tile ‹_› (right_ne_zero_of_smul hx)
      exact ⟨⟨A, by omega⟩, e⟩
    · exact (hx rfl).elim

theorem probe_expand (hp : 3 ≤ p.val) (hB : 2 ≤ B)
    (hk : Aimed k) (hs : TailSph B s) (n : ℕ) :
    (if 2 ∣ n then probe B k (n / 2) s else 0) =
      ∑ x ∈ tiles n, Classic.sign x • weight B k x s := by
  by_cases h : ∃ m, Rough B m ∧ 2 * m = n
  · obtain ⟨m,hm,rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right ..), Nat.mul_div_cancel_left _ (by decide)]
    exact probe_expand_good hp hB hk hs hm
  rw [Finset.sum_eq_zero]
  · split
    · have : ¬ Rough B (n / 2) := fun hr => h ⟨_,hr,Nat.mul_div_cancel' ‹_›⟩
      rw [probe_sparse this]; rfl
    · rfl
  · intro x hx
    by_contra hn
    obtain ⟨A,hr,_,d⟩ := lift_tile hx (right_ne_zero_of_smul hn)
    exact h ⟨_,hr,d⟩

theorem probe_one_ne (h : jumpN two k s ≠ 0) : probe B k 1 s ≠ 0 := by
  rw [probe_apply, ite_eq_left (rough_one _), HecN_one]
  exact readout_of_jumpN h

end OAI.NumberTheory.RankCircuits.XL.Cross
