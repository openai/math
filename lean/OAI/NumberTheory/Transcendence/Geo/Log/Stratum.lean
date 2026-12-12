module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # Closed strata -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.SnPair

open CategoryTheory AlgebraicGeometry

variable {S : Scheme.{0}} (X : SnPair S)

def active (x : X.bar.X) : Finset X.Label :=
  Set.toFinite {i | x ∈ (X.D i).support} |>.toFinset

lemma mem_active (x : X.bar.X) (i : X.Label) : i ∈ X.active x ↔ x ∈ (X.D i).support :=
  Set.Finite.mem_toFinset _

variable (t : Finset X.Label)

def stratumIdeal : X.bar.X.IdealSheafData := ⨆ i : t, X.D i

def stratum : SFT S := X.bar.closedSub (X.stratumIdeal t)

def stratumMap : X.stratum t ⟶ X.bar := X.bar.closedImm (X.stratumIdeal t)

instance : IsClosedImmersion (X.stratumMap t).hom :=
  inferInstanceAs (IsClosedImmersion (X.stratumIdeal t).subschemeι)

lemma ker_stratumMap : (X.stratumMap t).hom.ker = X.stratumIdeal t :=
  (X.stratumIdeal t).ker_subschemeι

instance : IsProjective (X.stratum t).π :=
  IsProjective.comp_isClosedImmersion (X.stratumMap t).hom _

instance : Smooth (X.stratum t).π :=
  (X.snc.stratum t (X.ker_stratumMap t)).smooth

lemma mem_range_stratumMap (x : X.bar.X) :
    x ∈ Set.range (X.stratumMap t).hom ↔ t ⊆ X.active x := by
  change x ∈ Set.range (X.stratumIdeal t).subschemeι ↔ _
  rw [Scheme.IdealSheafData.range_subschemeι, stratumIdeal,
    Scheme.IdealSheafData.support_iSup]
  simp [Finset.subset_iff, mem_active]

end OAI.NumberTheory.Transcendence.SnPair
