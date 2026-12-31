module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw

/-!
# Lower-bound comparison by adding chips to the fastest one
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
set_option autoImplicit false

namespace Surface

noncomputable def level {X A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    (P : Surface X A) (D : Set X) (c : ℝ) : ℝ :=
  rk (P.env D fun _ => c)

end Surface

namespace Fleet

open CategoryTheory.Langlands

open scoped Ac

variable [GenericKit.{0}] [Serre.Available.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

/-- Unary lower-bound comparison with the fastest chip, after applying density. -/
def SinglePinLaw (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type} {U : UFrame I} [U.CI] {y} (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
    (D : ∀ i, Vox R p (C i)) {v : Viewport U} (P : Reserve) {A : Badges} {b : Badge}
    h k,
    let G := f.gears S.chassis
    let one := (r.capsule D G P {b}).dialTone h v
    let many := (r.capsule D G P A).dialTone k v
    (∀ i, f.has (D i)) →
    r.Valid U A → A.slots = {b.slot} → FastestChip U A r.x (Function.swap r.micro) b →
    (∀ i, v.width i = 1) →
    one.Rich (r.Home U {b}) → many.Rich (r.Home U A) →
    ∀ c : ℝ, 0 < c →
    one.level (r.Home U {b}) c / r.s0.sigma {b} ≤ many.level (r.Home U A) c / r.s0.sigma A

end Fleet
end OAI.NumberTheory.Langlands.LatticeModifications
