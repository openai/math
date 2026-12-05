module
public import OAI.Yamabe.Sobolev.Domain
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace OAI

/-!
Support Sobolev spaces on the cigar, modeled on ℂ × ℝ × ℝ.
-/

namespace Yamabe.TorusCap.Cigar

public instance : Sobolev.DimensionLEFour.Rank ℂ 2 := ⟨Complex.finrank_real_complex⟩

end Yamabe.TorusCap.Cigar

end OAI
