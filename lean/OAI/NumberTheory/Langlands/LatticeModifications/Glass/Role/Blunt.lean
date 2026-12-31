module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Forecast

/-!
# Coarse field of the forecast
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal

variable [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l)
  {k : ℕ} (b : Audio f C P v)
  {X : Role U r} {N : Stand r.v {k}} (stall : X.Stall N)
include pier stall

lemma coarse_band (d : X.d.Valid r U X.A) : X.Coarse b N := by
  intro z hz
  obtain ⟨a, hp, g⟩ := get_narrow N.goodCone hz
  have plus : ∀ x ∈ N.cone, x + 1 ∈ N.cone := fun _ hx j =>
    ClockData.Drop.add_const (hx j) (Nat.one_le_cast.mpr p.property.one_lt.le) zero_le_one
  refine ⟨_, narrow_cone N.goodCone a, fun _ h => h.1, narrow_add_one plus, g,
    coarseCost (Fintype.card (S.Pegboard {k})) (X.rate * N.area) a, coarseCost_nonneg _
      (mul_nonneg X.rate_pos.le N.area_nonneg) hp.le, fun t => ?_⟩
  exact (weak_band pier b (X := X.loop t) (N := N)
    ⟨(fun _ => d), stall.good, stall.staff⟩).coarse hp

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
