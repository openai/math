module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation

/-!
# Coverage at every valid station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open Filter MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} {U : UFrame I} {r : Station I l y} {A : Badges}

theorem paired (v : r.Valid U A) : ∀ᶠ i in U.f, CompletePairing (r.v i) A.slots :=
  eventually_all.mpr fun z => (v.toll z.property).mono fun _ h => h.complete

theorem full_tier (v : r.Valid U A) (a : ℤ) {K : Set (AutoSpace S.n F)}
    (hK : IsCompact K) :
    ∃ n, ∀ᶠ i in U.f, Covers n a K (r.v i) A.slots := by
  obtain ⟨n,h⟩ := covers (l := l) (y := y) a hK
  exact ⟨n, (paired v).mono fun _ g => h _ _ g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
