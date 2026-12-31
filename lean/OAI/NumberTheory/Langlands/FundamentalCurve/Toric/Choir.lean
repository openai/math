module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Inlet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.SurTug

/-!
# Passing chorus tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

/-- Shape parameters for short and long chorus controls. -/
structure Tuning (s : Spin) (l : Lens) (short long : Shoal) : Prop where
  shortRoom : short.Room 1 l.f (2*l.h) 0.0001
  longRoom : long.Room s.d s.A (3/s.u^10) (10/s.u^9)
  shortDepth : l.f/2^s.k ≤ 2*l.h
  longDepth : s.d * ((s.A:ℝ)/2^s.k) ≤ 3/s.u^10

namespace Dial
variable (u : Inlet H s.k)
variable (d : Dial T (Grid s) U W) (f : u.I → BS W)
variable {m} (pz : Leaf T (Twin m) Z)
variable (p : Leaf T A X) (k : A → Fin s.d → ℤ)

structure Choir (short long : Shoal) (i : Ink T) : Prop where
  signal j : (f j).Signal
  stopped j : d.Stopped i (f j) (1/s.u^10)
  pulse : ∃ z, 0.004 ≤ d.throb (u.mixer.put f) pz (skewTo z)
  brief j : Halo short (fun z (_ : Fin 1) => u.pos j z)
    (fun z => d.slide (f j) pz (skewTo z))
  swell j : Halo long (fun z a => u.pos j (z a))
    (fun z => d.slide (f j) p (fun x => key (k x) z))
end Dial

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
