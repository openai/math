module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ComparisonLaws

/-!
# Extracting components of the master
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

open Arith.Local FinitePlaces

namespace etaleZ

variable {k : Type} [CommRing k] (ℓ : ℕ) [Fact ℓ.Prime]

lemma isBC_toQ (X : SchFT k) (i : ℤ) :
    IsBC (algebraMap ℤ_[ℓ] ℚ_[ℓ]) (toQ ℓ X i) :=
  IsBC.tensor _ _ _

def extToQ (good : SchFT k → Prop) :
    (etaleZ k ℓ).Ext (etaleQ k ℓ) (algebraMap ℤ_[ℓ] ℚ_[ℓ]) good where
  map _ := toQ ℓ _
  one _ := toQ_one ..
  pull _ _ f _ := toQ_pull ℓ f
  cup _ _ _ _ := toQ_cup ℓ
  isBC _ := isBC_toQ ℓ _

end etaleZ

def algEmb (ℓ : ℕ) [Fact ℓ.Prime] : qbar →+* Qpbar ℓ :=
  (IsAlgClosed.lift (R := ℚ)).toRingHom

variable {p : ℕ} {k : Type} [Field k] {H : Coh.{u} k qbar}

lemma Coh.Adelically.extract (h : H.Adelically p) (ℓ : AuxPrime p)
    (σ : qbar →+* Qpbar ℓ.num) :
    Nonempty (H.Ext ((etaleQ k ℓ.num).extend (GAdp.emb ℓ)) σ SQP) := by
  classical
  obtain ⟨s,rfl⟩ : ∃ s : (i : AuxPrime p) → qbar →+* Qpbar i.num, s ℓ = σ :=
    ⟨update (fun i => algEmb i.num) ℓ σ, update_self ..⟩
  obtain ⟨e⟩ := h s
  exact ⟨(H.extIncl _ _).trans (e.lift
    (((piEval _ ℓ SQP).trans (etaleZ.extToQ _ _)).trans
      ((etaleQ ..).extIncl (GAdp.emb ℓ) _))
    (GAdp.eval ℓ).toRingHom rfl)⟩

theorem AdelicComponents.assemblyStep : AdelicComponents.{u} where
  ext h ℓ _ hl := h.extract ⟨⟨ℓ, Fact.out⟩, hl⟩

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]
variable [EtaleOrientation] [CycleThm.{1}] [ScalarThm.{1,1}] [ScalarThm.{u,1}] [CompareChern.{u,1}]

lemma Coh.Adelically.good (h : H.Adelically p) : H.Good := by
  obtain ⟨ℓ⟩ := auxPrimeNonempty p
  obtain ⟨z⟩ := (etBasis_nonempty_iff (k := k) p ℓ.num).mpr ℓ.property
  obtain ⟨e⟩ := h.extract ℓ (algEmb _)
  exact (e.restrict (fun _ => SP.sqp)).good ((etaleQ.strong z).extend _)

lemma Coh.Adelically.oriented (h : H.Adelically p)
    {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k)
    {g : H.g (line k) 2} (ng : g ≠ 0) (σ : qbar →+* Qpbar ℓ) :
    let ρ := algebraMap ℚ_[ℓ] (Qpbar ℓ)
    ∃ e : H.Ext ((etaleQ k ℓ).extend ρ) σ SP,
      e.WithC1 (H.c1Of g) ((etaleQ k ℓ).extendC1 ρ (etaleQ.c1 z)) := by
  intro ρ
  obtain ⟨e⟩ := h.extract ⟨⟨ℓ, Fact.out⟩, (etBasis_nonempty_iff p ℓ).mp ⟨z⟩⟩ σ
  have a := h.good.strong ng
  have b := (etaleQ.strong z).extend ρ
  obtain ⟨_,hc⟩ := (e.restrict (fun _ => SP.sqp)).exists_normalized
    a.toBundleFormula a.toTheory.base b.toBundleFormula b.toTheory.base
  exact ⟨_,hc⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
