module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch

/-!
# Ordinary valuation, full station width
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}

def Fleet.Dividend [Serre.Available.{0}] (H : Fleet R p) (fit : l.Quake → Prop)
    (patch : Legend.Patch l) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type} {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    {U : UFrame I} [U.CI]
    {D : ∀ i, Vox R p (C i)} {r : Station I l y} {A},
  r.Valid U A →
  (∀ j ∈ A.slots, fit (r.v0.quake j)) →
  (∀ i, H.has (D i)) →
  ∀ {v : Viewport U}, v.width = 1 → ∀ hv {j}, A.slots = {j} →
  ∀ {P : Province l}, patch.OpenAt (P.legend y j) r.v0 →
  ∀ {e}, 0 ≤ e → P.O.weak (r.s0.dab r.x ⊤ A) e →
    rk (((r.capsule D (H.gears S.chassis) ⊤ A).dialTone hv v).env (r.Home U A)
      (fun x => Filter.limUnder x.f (fun jx => e (P.loc j jx.2)))) =
    r.s0.sigma A * P.O.pay (r.s0.dab r.x ⊤ A) e

end OAI.NumberTheory.Langlands.LatticeModifications
