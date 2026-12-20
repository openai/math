module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Pitch
public import OAI.NumberTheory.RankCircuits.XL.Classic.Engrave
public import OAI.NumberTheory.RankCircuits.XL.Classic.Wash
public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical

/-! Pitch lemmas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Music

variable {N : ℕ} {f : Music} {q : Primes}

theorem Sheet.hec (hf : Sheet N f) (hq : ¬ q.val ∣ N) : Sheet N (Hec q f) :=
  Fixed.hec hf (hf.sphere hq)

theorem Flagged.hec (hf : Flagged N f) (hq : ¬ q.val ∣ N) : Flagged N (Hec q f) :=
  Fixed.hec hf (hf.sheet.sphere hq)

variable [NeZero N]

theorem Flagged.pitch (hf : Flagged N f) (q : Primes) (n : ℕ) :
    note n (Hec q f) = note (q.val*n) f +
      if q.val ∣ n then (q : ℂ) * note (n/q.val) f else 0 := by
  rw [hec_note hf.sheet, Flagged.center hf _ (Zq_mem_center _)]

theorem ofRecords {a : ℕ → ℂ} (ha : Records N a) : ∃ f, Sheet N f ∧ notes f = a := by
  obtain ⟨t,h,e⟩ := records_iff.mp ha
  obtain ⟨f,hf,rfl⟩ := liftSheet h
  exact ⟨f,hf,e⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
