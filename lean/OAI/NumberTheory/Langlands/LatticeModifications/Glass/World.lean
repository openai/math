module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Years.SaleAPI.Sale
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker
public import OAI.NumberTheory.Langlands.LatticeModifications.Slow
import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier.LegacyHan

/-!
# Selling a year: the unconditional session inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

universe u

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{u}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

/-- Season certificates across all stations. -/
def Spring (f : Fleet R p) (l : S.Scope p) (T : Crystal.Tuning) : Prop :=
  ∀ {y : ℕ → S.QuakeShape} {I : Type u}
    {U : UFrame I} [U.CI] (r : Station I l y)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
    {P : Reserve} {v : Viewport U}
    (b : Audio f C P v),
    Forecast r b → FrameVow r b T

lemma world [Years.SaleAPI.{u}] [HasStucco.{u} S]
    {f : Fleet R p} {l : S.Scope p} {T : Crystal.Tuning}
    (loft : Loft f)
    (pier : Pier.{u} f l)
    (opal : f.Opal.{u} l)
    (openings : f.Opens.{u} l)
    (spring : Spring.{u} f l T) :
    ∃ tent, f.Issues.{u} l tent T := by
  choose Ω hood rights using openings
  refine ⟨⟨Ω, hood⟩, ?_⟩
  intro I y r C _ _ _ _ _ _ _ _ _ _ q U _ v h thick P
  let b := loft.audio P v h
  have fc := pier.forecast b r
  exact Years.SaleAPI.sells opal
    (fun y B n => rights y B n U b.vox b.has)
    thick fc (fun stall => pier.echoes b stall) (pier.calibrator fc) (spring r b fc)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
