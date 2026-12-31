module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hot
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Voice

/-!
# Ingress

License for entrances anchored on a chosen side.
This concerns pressures at active panel fees in a legend.
The currency is any station-hot surface. The claim is on literal coverage,
not just the averaged salary.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ingress

open Campaign

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

universe u

def Gate (π : Legend.Patch l) :=
  ∀ {I : Type} {U : UFrame I} {y} {r : Station I l y} {a}
    {v : Viewport U} {purse}
    {A : Type u} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {P : Surface (U.Sky (r.poses a)) A},
    r.Hot U a purse v P →
    ∀ {Z σ} {L : Legend l y Z σ}, Z = a.slots → π.ok L r.v0 →
    ∀ {b}, b ∈ L.O.costs →
    let fee : U.Sky (r.poses a) → ℝ := voice fun x => b (L.loc x.2)
    ∀ {x}, P.Covers x (r.Home U a) fee → ∀ t, P.Covers x (r.Inlet U a t) fee

end OAI.NumberTheory.Langlands.LatticeModifications.Ingress
