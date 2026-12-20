/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Archive.Record

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square


set_option synthInstance.maxSize 4096

namespace Archive

variable (z : Archive)

theorem main_primes (p : HPrime) : z.main.Has p ↔ p.num ≤ Q 100000000 :=
  Camp.main.mem_primes _

theorem main_n : z.main.n = pencilWidthN := rfl



theorem main_slots : hiSlot.Good z.main.u := by trop

end Archive

namespace Igneous

variable (E : EC.Env)

@[internal] def TestPrime (p : HPrime) := ★[j := job E](j.Test p)

end Igneous

namespace Archive

/-- At all sufficiently large retained primes on main, test units apply. -/
theorem main_test (z : Archive) (p : HPrime) (hp : z.main.Has p)
    (h : 1 ≺ p.num) : TestPrime z.E p := by
  have hcap := (z.main_primes p).mp hp
  have hab : std (z.E.C : ℝ) < p.num := by trop
  have hac : p.num ≤ master z.E := by trop
  standardize with hab hac
  exact ⟨fun hn => hab.not_ge (by exact_mod_cast z.E.bad_le _ hn),
    by exact_mod_cast hac⟩

end Archive
end OAI.NumberTheory.RankCircuits
