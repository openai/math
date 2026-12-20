module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Rules
public import OAI.NumberTheory.RankCircuits.XL.Classic.Concert
import OAI.NumberTheory.RankCircuits.XL.Classic.Mirror
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes

/-! Recover the complete Euler series. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

namespace Lead

variable [Sys.Euler] {A : Atlas} {N : ℕ} [NeZero N]
  {f : Music} (hf : Lead A N f) (ne : f ≠ 0) (hA : A.Pervasive)

include hf ne hA

theorem good (q) : A.good q ↔ N.factorization q.val = 0 :=
  ⟨fun g => by_contra fun e => (hf.ram ne hA e).1 g, fun e => (hf.unram ne hA e).1⟩

theorem recur (q : Primes) (n : ℕ) :
    note (q.val*n) f = A.trace q • note n f -
      if q.val ∣ n then A.det q • note (n/q.val) f else 0 := by
  by_cases e : N.factorization q.val = 0
  · obtain ⟨g,h⟩ := hf.unram ne hA e
    rw [eq_sub_iff_add_eq, Atlas.det, ite_eq_left g]
    have h' := congrArg (note n) h
    rw [hf.level.pitch] at h'
    simpa using h'
  · obtain ⟨ng,_,h⟩ := hf.ram ne hA e
    simp [Atlas.det, ng, ← up_note hf.level.sheet, h]

theorem melody (n : ℕ) : note n f = A.coeff n * note 1 f := by
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h, hf.level.sheet.note_zero_cusp hf.cusp]; simp
  · simpa using A.hear (fun n => note n f) (fun q _ n _ _ => hf.recur ne hA q n) h (rough_all n)

theorem first : note 1 f ≠ 0 := by
  intro h
  apply ne
  exact unique hf.level.sheet Fixed.zero fun n _ => by rw [hf.melody ne hA n, h, mul_zero, map_zero]

private theorem finale (e : irat (mirror N) • f = f ∨ irat (mirror N) • f = -f) :
    A.StrongAt N := by
  have h₁ := hf.first ne hA
  let t := (note 1 f)⁻¹ • f
  have ht : Lead A N t := hf.smul _
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne N), hf.good ne hA, fun q ng =>
    (hf.ram ne hA (mt (hf.good ne hA q).mpr ng)).2.1,
    (t 1).cuspForm ht.level.tone (ht.cusp 1), ?_, ?_⟩
  · rw [← show notes t = fun n => (A.coeff n : ℂ) by
        funext n
        rw [← note_eq, map_smul, hf.melody ne hA n, smul_eq_mul,
          mul_left_comm, inv_mul_cancel₀ h₁, mul_one]]
    exact ht.level.sheet.score
  · rw [Tone.coe_cuspForm, ← mirror_eval]
    unfold t
    rw [smul_comm (irat _)]
    rcases e with e|e
    · left; rw [e]
    · right; rw [e, smul_neg, Sect.neg_apply, map_neg]

theorem strong : A.StrongAt N := by
  by_cases e : irat (mirror N) • f = f
  · exact hf.finale ne hA (.inl e)
  have ht := (hf.move _ hf.level.mirror).sub hf
  exact ht.finale (sub_ne_zero.mpr e) hA (.inr (by rw [smul_sub, mirror_twice, neg_sub]))

end Lead

theorem concert [Sys.Euler] : Concert := by
  constructor
  intro A hA ha
  obtain ⟨N,_,f,hf,ne⟩ := lead ha
  exact ⟨N,hf.strong ne hA⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
