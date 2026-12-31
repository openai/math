module

public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Joint
public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Top
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Stacks truly pay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open Emolument Supply Custodian Lander Filter

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

variable (v : Vigil x U y)

/-- through a policy `b` -/
def Earned (b : PressureRoots.Bank) (u : Mask v) (d : v.Copy) : Prop :=
  ∀ᶠ i in U.f, ∀ A, v.ok i A →
    (bankBids b (v.year i) D v.a.T v.fuel.gears (fun j => A.withZoom (v.a.z j))
      (fun j => (v.gear j).c.W) (u A)).Envelope (d (v.year i) A)

variable {v}

theorem Print.earned {h u d} (hy : Print v h u d) : Earned v .double u d := by
  filter_upwards [hy] with i h A ok
  exact (h A ok).1

theorem Print.mono {h H u d} (hy : Print v h u d) (le : h ≤ H) : Print v H u d := by
  filter_upwards [hy] with i h A ok
  obtain ⟨pay,inside,cap⟩ := h A ok
  exact ⟨pay,inside,fun j => (cap j).trans (Depths.K_mono le _)⟩

variable {α : Type} [Fintype α] (u : α → Mask v) (d : α → v.Copy)

theorem earned_stack {b} (hy : ∀ a, Earned v b (u a) (d a)) :
    Earned v b (maximum v u) (stack v d) := by
  filter_upwards [eventually_all.mpr hy] with i h A ok
  exact envelope_ciSup (fun a => u a A) (fun a => d a (v.year i) A)
    (fun a => h a A ok)

theorem print_stack {h : ℝ} (hy : ∀ a, Print v h (u a) (d a)) :
    Print v h (maximum v u) (stack v d) := by
  filter_upwards [eventually_all.mpr hy, earned_stack u d (fun a => (hy a).earned)]
    with i h pay A ok
  exact ⟨pay A ok, fun j => Finset.sup_le fun a _ => (h a A ok).2.1 j,
    fun j => Finset.sup_le fun a _ => (h a A ok).2.2 j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
