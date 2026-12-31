module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.DuskEntry

/-!
# Rotating an appointment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup Dusk
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]

structure Visitor (W : Palace S) (T : Tower W.B) where
  d : Dusk.Entry W T
  k : T.K
  l : S.Scope d.donor.p

namespace Visitor
variable {W : Palace S} {T : Tower W.B} (v : Visitor W T)

abbrev z : T.Z := (1,v.k)
abbrev σ : S.split.G := GalCompact.artin T.K S.split v.k

structure Valid : Prop where
  place : v.l.v.val = v.σ • v.d.l.v.val
  cast : v.l.τ = W.P.cast S.split v.l.v
  reads : ∀ x, v.l.τ (v.σ x) = v.d.l.τ x

abbrev plain (d : Dusk.Entry W T) : Visitor W T :=
  ⟨d,1,d.l⟩

lemma valid_plain (d : Dusk.Entry W T) : (plain d).Valid where
  place := by simp [plain,σ]
  cast := rfl
  reads x := by simp [plain,σ]

end Visitor

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
