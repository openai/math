module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Baton
import OAI.NumberTheory.RankCircuits.XL.Classic.Growth
import Mathlib.NumberTheory.PrimesCongruentOne

/-! Minimal level for Atlas eigensystem. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto
namespace Music

def Riff (A : Atlas) (f : Music) : Prop :=
  ∀ᶠ q in cofinite, Hec q f = (A.trace q : ℂ) • f

structure Lead (A : Atlas) (N : ℕ) (f : Music) : Prop where
  level : Flagged N f
  riff : Riff A f
  min {M g} : 0 < M → M < N → Flagged M g → Riff A g → g = 0

variable {A : Atlas} {N : ℕ} {f g : Music}

namespace Riff

theorem zero : Riff A 0 := Eventually.of_forall fun q => by simp

theorem add (hf : Riff A f) (hg : Riff A g) : Riff A (f+g) := by
  filter_upwards [hf,hg] with q h k
  rw [Hec_add, h, k, smul_add]

theorem sub (hf : Riff A f) (hg : Riff A g) : Riff A (f-g) := by
  filter_upwards [hf,hg] with q h k
  rw [Hec_sub, h, k, smul_sub]

theorem smul (hf : Riff A f) (c : ℂ) : Riff A (c • f) := by
  filter_upwards [hf] with q h
  rw [Hec_smul, h, smul_comm]

theorem move (hf : Riff A f) (g : GA) : Riff A (g • f) := by
  filter_upwards [hf, eventually_sph f, g.eventually_integral] with q h s e
  rw [← s.shift_hec g e, h, smul_comm]

theorem batch (hf : Riff A f) {q : Primes} (b : Batch q) : Riff A (b.act f) := by
  rw [Batch.act_eq]
  exact Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => hf.move _)

end Riff

namespace Lead

theorem add (hf : Lead A N f) (hg : Lead A N g) : Lead A N (f+g) :=
  ⟨hf.level.add hg.level, hf.riff.add hg.riff, hf.min⟩

theorem sub (hf : Lead A N f) (hg : Lead A N g) : Lead A N (f-g) :=
  ⟨hf.level.sub hg.level, hf.riff.sub hg.riff, hf.min⟩

theorem smul (hf : Lead A N f) (c : ℂ) : Lead A N (c • f) :=
  ⟨hf.level.smul c, hf.riff.smul c, hf.min⟩

theorem move (hf : Lead A N f) (g : GA) (h : Flagged N (g • f)) : Lead A N (g • f) :=
  ⟨h, hf.riff.move g, hf.min⟩

theorem cusp [NeZero N] (hf : Lead A N f) : Cusp f := by
  obtain ⟨B,hB⟩ := large_iff.mp hf.riff
  obtain ⟨q,hq,l,d⟩ := Nat.exists_prime_gt_modEq_one B (NeZero.ne N)
  have h := hB ⟨q,hq⟩ l
  have c := wash_full (q := ⟨q,hq⟩) hf.level.sheet.full d
  rw [h, ← sub_smul] at c
  exact (cuspSpace.smul_mem_iff (sub_ne_zero.mpr
    (by exact_mod_cast A.trace_excludes ⟨q,hq⟩))).mp c

end Lead

theorem lead (ha : A.WeakMod) : ∃ N, NeZero N ∧ ∃ f, Lead A N f ∧ f ≠ 0 := by
  classical
  have h : ∃ N, NeZero N ∧ ∃ f, Flagged N f ∧ Riff A f ∧ f ≠ 0 := by
    obtain ⟨B,N,hN,F⟩ := ha
    have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨f,hf,e⟩ := ofRecords F
    have hi (n : ℕ) : note n f = A.cut B n := by rw [note_eq, e]
    have h : ∀ᶠ q in cofinite, Hec q f = (A.trace q : ℂ) • f ∧ Zq q • f = f := by
      filter_upwards [large_val B, crisp N, A.often] with q hq c g
      apply c.pitch hf (hf.smul _)
      intro n _
      rw [map_smul, smul_eq_mul, hi, hi, hi]
      rw [A.cut_rec_good q hq g]
      push_cast
      abel
    refine ⟨N, this, f, Sheet.flag hf (h.mono fun _ => And.right), h.mono fun _ => And.left, ?_⟩
    intro he
    simpa [he] using hi 1
  obtain ⟨hp,f,l,r,nz⟩ := Nat.find_spec h
  refine ⟨_, hp, f, ⟨l,r,?_⟩, nz⟩
  intro M g pos lt level riff
  by_contra ne
  exact Nat.find_min h lt ⟨⟨pos.ne'⟩, g, level, riff, ne⟩

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
