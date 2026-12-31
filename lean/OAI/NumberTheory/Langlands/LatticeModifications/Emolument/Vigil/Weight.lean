module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Record

/-!
# Weighted amounts

Transaction price: through physical years as
the weighted sum of normalized earnings. Weights through
stampings; so in particular on a probe one can use its tags.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

namespace Vigil

set_option autoImplicit false

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}

open PIT
open scoped _root_.Topology

variable (v : Vigil x U y) {t : Batch v.machine.N}

def weight (m : Stamping t) (i : I) (j : (t i).idx) : ℝ :=
  (v.machine.bench i).rank (Split.aux t i j) * (v.s₀.s i).unit (m i j)

theorem weight_nonneg (m : Stamping t) (i : I) (j : (t i).idx) :
    0 ≤ v.weight m i j :=
  mul_nonneg ((v.machine.bench i).rank_nonneg _) ((v.s₀.s i).unit_pos _).le

theorem total (m : Stamping t) (i : I) :
    ∑ j, v.weight m i j = Stamping.mass v.s₀ m i := rfl

def normalized (d : v.Copy) (i : I) (A : Badges) : ℝ :=
  let B := d (v.year i) A
  gap (v.low A B i) (B i) / (v.W * v.dA A i)

variable {v}

def amount (m : Stamping t) (d : v.Copy) (r : Receipts v.machine t)
    (i : I) : ℝ :=
  ∑ j, v.weight m i j * v.normalized d i (r i j).root.pay

variable [Serre.Available.{0}]

theorem Recorded.amount {z fee} {hi lo : v.Bill t} {price}
    (rec_ : v.Recorded z t fee hi lo price)
    {h} (b : v.Bounded h fee) {d} (ready : v.Ready h fee d)
    {m : Stamping t} (f : Floats v.s₀ z m)
    {r : Receipts v.machine t} (valid : Receipts.Valid U r) :
    Tendsto (amount m d r) U.f (𝓝 price) := by
  refine (rec_.presented b ready _ valid).amount.congr' ?_
  filter_upwards [rec_.covers _ f _ valid] with i ih
  apply Finset.sum_congr rfl
  intro j _
  have eq := (ih j).2
  unfold Numbered at eq
  unfold weight wages
  rw [mul_comm, eq, mul_assoc]
  simp only
  rw [mul_comm (_ / _)]
  rfl

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
