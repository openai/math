module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample

/-!
# Degree-d unramified alphabet for the period window

Here `A` is the sample at Witt length one (before taking the stack).
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open MT

structure FieldSample (p : ℕ) [Fact p.Prime] (d : ℕ) where
  A : Sample p 1
  card : Nat.card A = p ^ d
  width : A.width = d * Real.log p
  frob (x : A) : x ^ (p ^ d) = x
  field_ok : IsField A

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
