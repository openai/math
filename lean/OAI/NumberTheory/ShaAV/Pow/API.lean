module

public import OAI.NumberTheory.ShaAV.Statement.AbVar

/-!
# Multiplication on an abelian variety: pointwise consequences

Over a field of characteristic zero, multiplication by any positive integer
is étale and surjective. Here we isolate consequences on points with values
in algebraically closed fields.
-/

public section

namespace SAV

class PowAPI : Prop where
  /-- Surjectivity of multiplication on geometric points. -/
  surj {k : Type} [Field k] [CharZero k] (A : AbVar k)
    (F : Type) [Field F] [Algebra k F] [IsAlgClosed F] {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun x : A.Point F => n • x)
  /-- Finiteness at each torsion level. -/
  finite {k : Type} [Field k] [CharZero k] (A : AbVar k)
    (F : Type) [Field F] [Algebra k F] {n : ℕ} (hn : 0 < n) :
    {x : A.Point F | n • x = 0}.Finite
  /-- No new torsion after extending an algebraically closed field. -/
  desc {k : Type} [Field k] [CharZero k] (A : AbVar k) {n : ℕ} (hn : 0 < n)
    {F L : Type} [Field F] [Algebra k F] [IsAlgClosed F] [Field L] [Algebra k L]
    (f : F →ₐ[k] L) (x : A.Point L) (hx : n • x = 0) :
    ∃ y : A.Point F, n • y = 0 ∧ A.map f y = x

end SAV
