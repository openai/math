module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.SlotRights
public import OAI.NumberTheory.Langlands.LatticeModifications.Opal

/-!
# Years legacy law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

universe u

/-- At a session with the legacy certificates, the counter has a license. -/
class SaleAPI : Prop where
  sells
    {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type u}
    {U : UFrame I} {r : Station I l y}
    [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
    [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
    [U.CI]
    {b : Audio f C P v} {tent : BoxTent S} {T : Tuning} :
    Fleet.Opal.{u} f l →
    (∀ shape B n, SlotRights l U b.vox (f.gears S.chassis) shape B n (tent.Ω shape B n)) →
    v.Thick → Forecast r b → Ear r b → Calibrator r b → FrameVow r b T →
    (b.counter r).License P tent T

end OAI.NumberTheory.Langlands.LatticeModifications.Years

