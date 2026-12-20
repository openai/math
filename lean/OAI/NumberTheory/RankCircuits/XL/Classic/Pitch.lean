module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Sheet
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hecke
import OAI.NumberTheory.RankCircuits.XL.Auto.SectHecke
import OAI.NumberTheory.RankCircuits.XL.Classic.Stretch

/-! Hecke note formula. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

open OAI.NumberTheory.Transcendence.MixedTate.Modular

open Auto.Hecke

variable {f : Music} {N : ℕ}

theorem Sheet.Z (hf : Sheet N f) (q : Primes) : Sheet N (Zq q • f) := by
  intro _ g hg
  rw [← mul_smul, Subgroup.mem_center_iff.mp (Zq_mem_center q) _, mul_smul, hf _ g hg]

variable [NeZero N]

theorem up_note (hf : Sheet N f) (q : Primes) (n : ℕ) :
    note n (Up q f) = note (q.val*n) f := by
  suffices Score ((Up q f) 1).val (fun n => note (q.val*n) f) from
    congrFun (Tone.plays this) n
  rw [Sect.Up_one q hf, map_sum]
  apply Eq.mp _ (hf.score.mean q.prop.pos)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Tone.smul_def, Tone.val_slash, map_inv, tri_B _ (by simp [stepA, QG.primeA])]
  simp [stepA, QG.primeA]

theorem hec_note (hf : Sheet N f) (q : Primes) (n : ℕ) :
    note n (Hec q f) = note (q.val*n) f +
      if q.val ∣ n then (q : ℂ) * note (n/q.val) (Zq q • f) else 0 := by
  rw [note_eq, notes_apply, Sect.Hec_one q hf, map_add, Pi.add_apply]
  change note n (Up q f) + _ = _
  rw [up_note hf]
  congr 1
  refine congrFun (Tone.plays (a := fun n =>
    if q.val ∣ n then (q : ℂ) * note (n/q.val) (Zq q • f) else 0) ?_) n
  rw [Tone.val_inv_smul, tri_B _ rfl]
  exact (score_v q.prop.pos).mpr (hf.Z q).score

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
