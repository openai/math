module

public import OAI.NumberTheory.Langlands.LatticeModifications.Physical

/-! # Registration with the evaluation fixed -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}]



namespace Vestibule

open CategoryTheory.Langlands

variable (W : Vestibule S) (p : Nat.Primes)
variable [(W.B.prime p).Central]

/-- Sample at a fixed evaluation. -/
structure Spot (e : (W.B.prime p).Eval)
    (C : Ac.{0}) [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C] where
  F : STFun (W.B.prime p).Tors C
  h : F.LocalTensor
  k : ∀ X, len C (F X) = e.length X

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {W p} {e : (W.B.prime p).Eval}

abbrev Spot.sample (x : W.Spot p e C) : SkySample (W.B.prime p) C :=
  ⟨e, x.F, x.h, x.k⟩

/-- To prove a projection+vocal statement at e it suffices to do so
for actual samples at e. Generalize the projection+vocal pair only. -/
@[elab_as_elim]
theorem Registered.atSpot {motive : ∀ (V : TFun W.B.R.N (FB C)),
    Vocal (W.f.rep.seq V.core) (W.fiber p e) → Prop}
    {V : TFun W.B.R.N (FB C)} {v}
    (h : W.Registered p e V v)
    (mk : ∀ x : W.Spot p e C, x.sample.Actual →
      motive x.sample.projection (W.f.lift.vocal x.sample)) :
    motive V v := by
  obtain ⟨s, hs⟩ := h
  exact mk ⟨s.F, s.h, s.k⟩ hs

end Vestibule
end OAI.NumberTheory.Langlands.LatticeModifications
