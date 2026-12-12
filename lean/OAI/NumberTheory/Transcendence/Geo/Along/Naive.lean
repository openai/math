module

public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Along.Diag
public import OAI.NumberTheory.Transcendence.Geo.Along.Pull

/-!
# Naïve de Rham and changes of base on cells

In particular, going back and forth between a cell on an index
category (viewpoint compatible with log families)
and a cell on `SchFT` (viewpoint compatible with singular, Betti,
and other realization theories).
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible]
  DiffSpace.derived
  LogFam.space LogFam.Map.space LogFam.spaceScalar
attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

open Geo

namespace Cell

variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
variable {X Y : Cell (SchFT K)} {U : Cell (SchFT L)} {W : Cell (SchFT M)}

/-- Naïve de Rham cohomology of a cell. -/
abbrev HN (X : Cell (SchFT K)) (i : ℤ) := (X.coh (N K)).H i

variable {i : ℤ}

/-- Pullback on naïve de Rham cohomology. -/
def pullN (i : ℤ) (f : X ⟶ Y) : Y.HN i →ₗ[K] X.HN i :=
  (pull (N K) f).HLinear (pull_linear _ _ f) i

namespace Along
variable {σ : K →+* L} {τ : L →+* M}
variable (f : Along U X (Sp.map σ))

/-- Pullback on naïve de Rham cohomology over an arbitrary ring map. -/
def pullN (f : Along U X (Sp.map σ)) (i : ℤ) : X.HN i →ₛₗ[σ] U.HN i :=
  (f.pull (Nbase σ)).HSemilinear (f.pull_semilinear (Nbase_semi σ)) i

lemma pullN_apply (x : X.HN i) :
    f.pullN i x = (f.pull (Nbase σ)).H i x := rfl

lemma pullN_vert (a : X ⟶ Y) (i : ℤ) :
    ((vert a).cast Sp.map_id.symm).pullN i = Cell.pullN i a := by
  ext
  rw [pullN_apply, pull_cast_vert _ _ _ (naiveBase_id _)]
  rfl

lemma pullN_comp (g : Along W U (Sp.map τ)) (x : X.HN i) :
    (g.comp' f _ (Sp.map_comp τ σ).symm).pullN i x = g.pullN i (f.pullN i x) := by
  rw [pullN_apply, pull_comp' _ _ _ _ _ _ _ (naiveBase_comp _ σ τ), Cx.Hom.comp_H]
  rfl

lemma pullN_comp' (g : Along W U (Sp.map τ)) (ρ : K →+* M)
    (e : Sp.map τ ≫ Sp.map σ = Sp.map ρ) (x : X.HN i) :
    (g.comp' f _ e).pullN i x = g.pullN i (f.pullN i x) := by
  have : τ.comp σ = ρ := by
    simpa only [Sp.pre_map] using congrArg Sp.pre ((Sp.map_comp τ σ).trans e)
  subst ρ
  exact pullN_comp f g x

end Along

/-! ### Identification for diagrams -/

open LogSch LogFam

variable {J : Type*} [Category* J]
variable {X₀ : J ⥤ SchFT K} {Y₀ : J ⥤ SchFT L}

/-- Scalar on de Rham cochains of an ordinary family. -/
instance : Cx.ScalarF K (DR (X₀ ⋙ ofSFT (Sp K))) :=
  drScalar _ (spScalars K)

/-- Cohomology of a cell pulled around a change of diagram category. -/
def HMapEquiv {D : Type*} [Category* D] (A : Cell J) (X : J ⥤ D)
    (F : Dᵒᵖ ⥤ Cx) (R : Type*) [Ring R] [Cx.ScalarF R F] (i : ℤ) :
    ((A.map X).coh F).H i ≃ₗ[R] (A.coh (X.op ⋙ F)).H i :=
  { Cx.isoHEquiv (A.cohMapIso X F) i with
    map_smul' := (A.cohMapIso_linear X F R).H_smul }

section
variable {D : Type*} [Category* D] (A : Cell J) (X : J ⥤ D)
  (F : Dᵒᵖ ⥤ Cx) (R : Type*) [Ring R] [Cx.ScalarF R F]

lemma HMapEquiv_apply (x) :
    A.HMapEquiv X F R i x = (A.cohMapIso X F).hom.H i x := rfl

lemma HMapEquiv_symm_apply (x) :
    (A.HMapEquiv X F R i).symm x = (A.cohMapIso X F).inv.H i x := rfl

lemma HMapEquiv_nat {G : Dᵒᵖ ⥤ Cx} (S : Type*) [Ring S] [Cx.ScalarF S G]
    (α : Cx.NatX F G) (x) :
    A.HMapEquiv X G S i (((A.map X).cohNat α).H i x) =
      (A.cohNat (α.whisker X.op)).H i (A.HMapEquiv X F R i x) :=
  Cx.square_H_apply (cohMapIso_nat ..) x

end

/-- Recover a cell on the index category from a cell on `SchFT`
built with `Cell.map`. -/
def mapN (A : Cell J) (X : J ⥤ SchFT K) (i : ℤ) :
    (A.map X).HN i ≃ₗ[K] (A.coh (DR (X ⋙ ofSFT (Sp K)))).H i :=
  A.HMapEquiv X (N K) K i

lemma mapN_apply (A : Cell J) (x : (A.map X₀).HN i) :
    A.mapN X₀ i x = (A.cohMapIso X₀ (N K)).hom.H i x := rfl

lemma mapN_pull (A : Cell J) {σ : K →+* L}
    (c : SFT.CartNat (Sp.map σ) Y₀ X₀) (x : (A.map X₀).HN i) :
    A.mapN Y₀ i ((A.cartAlong c).pullN i x) =
      (A.cohNat c.units.dr).H i (A.mapN X₀ i x) := by
  refine Cx.square_H_apply (Along.pull_cartAlong (Nbase σ) A c c.units.dr ?_) x
  intro j
  let e := ((c.app j).iso ((X₀.obj j).cart (Sp.map σ))).hom
  let f := (ofSFT (Sp L)).map e
  let g := (naiveCart σ).app (X₀.obj j)
  refine (DiffSpace.derived.map_comp f.space g.space).symm.trans ?_
  refine congrArg DiffSpace.derived.map ?_
  show _ = (c.units.app j).space
  rw [← Map.space_comp]
  exact Map.space_congr (toUnits_ext ((c.app j).iso_hom _))

end Cell
end OAI.NumberTheory.Transcendence
