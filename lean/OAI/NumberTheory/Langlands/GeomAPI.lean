module

public import OAI.NumberTheory.Langlands.FRep.GeoInductionDefs
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT

/-!
# Geometricity and Hodge–Tate weights of induced representations — interface

`IndGeomAPI` is the proposition bundling the main properties here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

class IndGeomAPI [PeriodRings] : Prop where
  localGeometric_galInd_iff {p : ℕ} [Fact p.Prime]
      {K M : Type} [NontriviallyNormedField K] [NontriviallyNormedField M]
      [LocalFld K] [LocalFld M] [IsUltrametricDist K] [IsUltrametricDist M]
      (X : FRep (QpBar p) (AbsGal M)) (f : ClosureHom K M)
      [f.galMap.toMonoidHom.range.FiniteIndex] (hf : Isometry f.base) :
      (X.galInd f).LocalGeometric ↔ X.LocalGeometric
  geometric_galInd_iff {p : ℕ} [Fact p.Prime]
      {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
      (X : FRep (QpBar p) (AbsGal L)) (f : ClosureHom F L) :
      (X.galInd f).Geometric ↔ X.Geometric
  ht_galInd {p : ℕ} [Fact p.Prime]
      {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
      {X : FRep (QpBar p) (AbsGal L)} (hX : X.Geometric)
      (f : ClosureHom F L) (τ : F →+* QpBar p)
      [Fintype {σ : L →+* QpBar p // σ.comp f.base = τ}] :
      (X.galInd f).ht τ = ∑ σ : {σ : L →+* QpBar p // σ.comp f.base = τ}, X.ht σ.1
  arithWeight_galInd {p : ℕ} [Fact p.Prime]
      {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
      {X : FRep (QpBar p) (AbsGal L)} (hX : X.Geometric)
      (f : ClosureHom F L) :
      (X.galInd f).arithWeight = X.arithWeight

namespace FRep

variable [PeriodRings] [IndGeomAPI] {p : ℕ} [Fact p.Prime]
  {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  {K M : Type} [NontriviallyNormedField K] [NontriviallyNormedField M]
  [LocalFld K] [LocalFld M] [IsUltrametricDist K] [IsUltrametricDist M]

export IndGeomAPI (localGeometric_galInd_iff geometric_galInd_iff)
namespace Geometric
export IndGeomAPI (ht_galInd arithWeight_galInd)
end Geometric

theorem LocalGeometric.galInd {X : FRep (QpBar p) (AbsGal M)} (hX : X.LocalGeometric)
    (f : ClosureHom K M) [f.galMap.toMonoidHom.range.FiniteIndex] (hf : Isometry f.base) :
    (X.galInd f).LocalGeometric :=
  (X.localGeometric_galInd_iff f hf).2 hX

variable {X : FRep (QpBar p) (AbsGal L)}

theorem Geometric.galInd (hX : X.Geometric) (f : ClosureHom F L) :
    (X.galInd f).Geometric :=
  (X.geometric_galInd_iff f).2 hX

theorem Geometric.forall_ht_galInd_iff (hX : X.Geometric) (f : ClosureHom F L) (P : ℤ → Prop) :
    (∀ τ, ∀ i ∈ (X.galInd f).ht τ, P i) ↔ (∀ σ, ∀ i ∈ X.ht σ, P i) := by
  classical
  simp only [hX.ht_galInd, Multiset.mem_sum, Finset.mem_univ, true_and]
  exact ⟨fun h σ i hi => h _ i ⟨⟨σ,rfl⟩, hi⟩,
    fun h _ _ ⟨σ, hi⟩ => h σ.1 _ hi⟩

theorem Geometric.effective_galInd_iff (hX : X.Geometric) (f : ClosureHom F L) :
    (X.galInd f).Effective ↔ X.Effective :=
  hX.forall_ht_galInd_iff f (0 ≤ ·)

theorem Geometric.htRange_galInd_iff (hX : X.Geometric) (f : ClosureHom F L) (a b : ℤ) :
    (X.galInd f).HTRange a b ↔ X.HTRange a b :=
  hX.forall_ht_galInd_iff f (· ∈ Set.Icc a b)

end FRep

end OAI.NumberTheory.Langlands
