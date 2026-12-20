module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Lead
public import OAI.NumberTheory.RankCircuits.XL.Auto.Lowering

/-! Newness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

namespace Lead

variable {A : Atlas} {N : ℕ} {f : Music} {q : Primes} {n : ℕ}

theorem stable (hf : Lead A N f) (he : N.factorization q.val = n) :
    Stable q (flag q n) f := by
  subst n; exact hf.level q

theorem W (hf : Lead A N f) (he : N.factorization q.val = n) :
    Lead A N (Wq q n • f) :=
  hf.move _ (hf.level.W (by rw [Level.gamma0_apply, he]))

theorem W2 (hf : Lead A N f) (q : Primes) (n : ℕ) :
    Wq q n • Wq q n • f = f := by
  rw [← mul_smul]
  exact Flagged.center hf.level _ (Wq_sq_center q n)

variable [NeZero N]

theorem lower (hf : Lead A N f) (he : N.factorization q.val = n) :
    Lower q n f = 0 := by
  cases n with
  | zero => exact Lower_zero_idx q f
  | succ n =>
    have d := (q.prop.dvd_iff_one_le_factorization (NeZero.ne N)).mpr (by omega)
    have hp := Nat.pos_of_ne_zero (NeZero.ne N)
    refine hf.min (Nat.div_pos (Nat.le_of_dvd hp d) q.prop.pos)
      (Nat.div_lt_self hp q.prop.one_lt) ?_ (hf.riff.batch (Hecke.lowerBatch ..))
    intro r
    rw [Level.gamma0_apply, Nat.factorization_div d, Finsupp.tsub_apply,
      q.prop.factorization]
    by_cases eq : r = q
    · subst r; rw [Finsupp.single_eq_same, he, Nat.add_sub_cancel]
      exact Stable.lower (hf.stable he)
    · rw [Finsupp.single_eq_of_ne (fun h => eq (Subtype.ext h)), Nat.sub_zero]
      exact (hf.stable (q := r) rfl).Lower_away _ eq

theorem fresh (hf : Lead A N f) (he : N.factorization q.val = n) :
    New q n f :=
  ⟨hf.stable he, hf.lower he, (hf.W he).lower he⟩

end Lead

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
