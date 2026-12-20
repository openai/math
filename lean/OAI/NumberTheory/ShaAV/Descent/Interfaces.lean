module

public import OAI.NumberTheory.ShaAV.Statement.Finiteness

/-! # Interfaces between finiteness and corollaries -/

public section

set_option autoImplicit false

namespace SAV

/-- Finiteness, including for finite extensions. -/
class ShaFinite : Prop where
  finite {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K] : Finite (A.Sha K)

theorem ShaFinite.theorem1_2 [ShaFinite] : Theorem1_2 :=
  fun k _ _ A => ShaFinite.finite A k

/-- Mordell–Weil finite generation. -/
class MW : Prop where
  fg {k : Type} [Field k] [NumberField k] (A : AbVar k)
    (K : Type) [Field K] [NumberField K] [Algebra k K] : Module.Finite ℤ (A.Point K)

end SAV
