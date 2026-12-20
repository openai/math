module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleChern
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.RationalClass

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

class EtaleOrientation : Prop where
  oriented {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k) :
    (etaleQ k ℓ).Oriented (etaleQ.c1 z)

variable {k : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]

namespace etaleQ

abbrev trace (z : EtBasis ℓ k) : (etaleQ k ℓ).Trace :=
  (etaleQ k ℓ).canonicalTrace (c1 z)

lemma strong [EtaleOrientation] [CycleThm.{1}] [IsAlgClosed k] (z : EtBasis ℓ k) :
    (etaleQ k ℓ).Strong (c1 z) (trace z) :=
  (EtaleOrientation.oriented z).strong

end etaleQ

class RationalEtaleClasses : Prop where
  toQ_cl {k : Type} [Field k] [IsAlgClosed k]
    {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k)
    (X : SchFT k) (hx : SP X) (r : ℕ) (u : X.Cycles r) :
    etaleZ.toQ ℓ X (2*r) (etaleZ.cl z X r u) =
      (etaleQ k ℓ).cycle (etaleQ.c1 z) X r u

namespace etaleQ

variable [IsAlgClosed k] [LocalEtaleClass] [RationalEtaleClasses]

lemma cycle_twist (z : EtBasis ℓ k) (X : SchFT k) (hx : SP X) (r : ℕ)
    (a : ℤ_[ℓ]ˣ) (u : X.Cycles r) :
    (etaleQ k ℓ).cycle (c1 (z.twist a)) X r u =
      (algebraMap ℤ_[ℓ] ℚ_[ℓ] (↑a⁻¹ : ℤ_[ℓ]))^r • (etaleQ k ℓ).cycle (c1 z) X r u := by
  have := hx.1
  rw [← RationalEtaleClasses.toQ_cl _ X hx, ← RationalEtaleClasses.toQ_cl z X hx, etaleZ.cl_twist,
    map_smulₛₗ, map_pow]

end etaleQ

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
