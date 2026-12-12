module

public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Geo.Topos.CellH

/-!
# Étale cell cohomology as site diagram cohomology

Bridge convenience lemmas. `Cell.hcellEX` (or additive version
`hcellAdd` for general coefficients) mediated conversions so that
definitional equality checks may be minimized.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

variable {I J : Type*} [Category* I] [Category* J]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable (W : Cell J) (F : J ⥤ Scheme.{0})
variable (R : Type*) [Ring R]
variable (i : ℤ)

def hcellAdd (A : Type*) [AddCommGroup A] (i : ℤ) :
    W.HEX F A i ≃+ (etSites.pre F).H W A i :=
  AddEquiv.refl _

lemma hcellAdd_smul [Module R A] (r : R) (x : W.HEX F A i) :
    W.hcellAdd F A i (r • x) = r • W.hcellAdd F A i x :=
  rfl

lemma hcellAdd_postEX (a : A →+ B) (x : W.HEX F A i) :
    W.hcellAdd F B i (W.postEX F i a x) =
      (Sites.Map.id (etSites.pre F)).contra W i a (W.hcellAdd F A i x) := by
  rw [Sites.Map.contra_id_eq]
  rfl

def hcellEX : W.HEX F R i ≃ₗ[R] (etSites.pre F).H W R i where
  __ := W.hcellAdd F R i
  map_smul' := hcellAdd_smul W F R i

lemma hcellEX_apply (x : W.HEX F R i) :
    W.hcellEX F R i x = W.hcellAdd F R i x :=
  rfl

lemma hcellEX_postEX {D : Type*} [Ring D] (a : R →+ D) (x : W.HEX F R i) :
    W.hcellEX F D i (W.postEX F i a x) =
      (Sites.Map.id (etSites.pre F)).contra W i a (W.hcellEX F R i x) :=
  W.hcellAdd_postEX F i a x

variable {F} in
lemma hcellEX_natEX {G : J ⥤ Scheme.{0}} (f : F ⟶ G) (x : W.HEX G R i) :
    W.hcellEX F R i (W.natEX R i f x) =
      (etSites.preMap f).restrict W R i (W.hcellEX G R i x) :=
  rfl

variable {W} in
lemma hcellEX_pullEX {V : Cell J} (f : V ⟶ W) (x : W.HEX F R i) :
    V.hcellEX F R i (pullEX F R i f x) =
      ((etSites.pre F).constants R).hpull f i (W.hcellEX F R i x) :=
  rfl

lemma hcellEX_mapEX (X : Cell I) (K : I ⥤ J) (x : (X.map K).HEX F R i) :
    X.hcellEX (K ⋙ F) R i (X.mapEX K F R i x) =
      ((etSites.pre F).constants R).hpre K X i ((X.map K).hcellEX F R i x) :=
  rfl

end OAI.NumberTheory.Transcendence.Cell
