module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Fountain.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Jog

/-!
# An annual spring
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission Filter Wall

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
  [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {b : U.Branch (stage V)}
  {c c' F : Face} {B C : Forecourt l}

namespace Fountain

variable {M : Seal.Mode} {border : Legend.Patch l}

/-- Relation of calls for a jog of the quake. -/
def calls (B C : Forecourt l) (J : g.Jog) (x : B.A.Call) (y : C.A.Call) :=
  ∃ z z', J.Rel z z' ∧ x = B.call z ∧ y = C.call z'

/-- Any station resolving the visible angle. -/
def Well (q : Film l K S) (border : Legend.Patch l)
    (A : B.Stage c) (t : Terrain l y) (j : ℕ)
    (u : Deck frame) (m : (S.theme Index).Records) : Prop :=
  Source border A t j ∧
  u.Covers c ∧
  (∃ F, t.Fits F ∧ u.Under F) ∧
  (q.patch fun _ => t).OK u m

structure Pays (f : q.Fountain D) (border : Legend.Patch l)
    (T : Face → Tariff) : Prop where
  spray {c : Face} {B : Forecourt l} {A : B.Stage c} {y} {t : Terrain l y} {j w} :
    Source border A t j → 1 ≤ w → (f.spray A t w).Pays (T c)
  spring {c : Face} {B : Forecourt l} {A : B.Stage c} {y} {t : Terrain l y} {j w u m} :
    Well q border A t j u m → 1 ≤ w → (f.spring A t w u m).Pays (T c)

/-- Bare annual ABI. -/
structure Annual (f : q.Fountain (bareDepot K M)) (border : Legend.Patch l) : Prop
    extends Quiet f border where
  pays : ∃ T, f.Pays border T
  offers {c c' : Face} {B C : Forecourt l} {A : B.Stage c} {A' : C.Stage c'}
    {y y'} {t : Terrain l y} {t' : Terrain l y'} {j u m v n w J r} :
    Well q border A t j u m → Well q border A' t' j v n → 1 ≤ w →
    u ⊆ v → Theme.Records.Augment frame c m c' n r → FieldSetup.Jog.Runs J c t t' j →
    (f.spring A t w u m).Offers (calls B C J) (c.extendTo c') (f.spring A' t' w v n)
      (((q.years fun _ => w).stage frame).cast M c m c' n)
  delivers {c : Face} {B C : Forecourt l} {A : B.Stage c} {A' : C.Stage c}
    {y y'} {t : Terrain l y} {t' : Terrain l y'} {j u m v n w J r} :
    Well q border A t j u m → Well q border A' t' j v n → 1 ≤ w →
    u ⊆ v → Theme.Records.Augment frame c m c n r → FieldSetup.Jog.Runs J c t t' j →
    (f.spring A t w u m).Delivers (calls B C J) LinearMap.id (f.spring A' t' w v n)
      ((bareDepot K M).incl frame (q.years fun _ => w) c m n) r

end Fountain
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
