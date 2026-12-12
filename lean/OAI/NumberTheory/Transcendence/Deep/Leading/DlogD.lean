module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Dlog
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm

/-!
# Algebraic de Rham class of dlog

* `SFT.formsD` is the canonical map global forms (cohomology) to HD (single-cell).
* `SFT.dlogD` is the class of a unit's logarithmic differential.
* `Gm.dlogD` is the special class on the multiplicative group.
-/

@[expose] public section
noncomputable section

namespace AlgebraicGeometry
open OAI.NumberTheory.Transcendence Geo Cell CategoryTheory Opposite

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
  SFT.dlog

variable {K L : Type} [Field K] [Field L]
  {X Y : SchFT K} {T : SchFT L} {σ : K →+* L} {i : ℤ}

namespace SFT

/-- From global algebraic forms to algebraic de Rham cohomology. -/
def formsD (X : SchFT K) (i : ℤ) : ((NΓ K).obj (op X)).H i →ₗ[K] (single X).HD i :=
  (singleD i X).symm.toLinearMap ∘ₗ
    ((dRforms K).app (op X)).HLinear (dRforms_linear _) i

lemma singleD_formsD (x) :
    singleD i X (X.formsD i x) = ((dRforms K).app (op X)).H i x :=
  (singleD i X).apply_symm_apply _

lemma formsD_eq (x) :
    X.formsD i x =
      (single X).fromForms i ((cohSingleIso (NΓ K) X).inv.H i x) := by
  apply (singleD i X).injective
  rw [singleD_formsD, singleD_fromForms]
  simp

lemma fromForms_eq_formsD (x) :
    (single X).fromForms i x =
      X.formsD i ((cohSingleIso (NΓ K) X).hom.H i x) := by
  apply (singleD i X).injective
  rw [singleD_fromForms, singleD_formsD]

lemma pullD_formsD (f : X ⟶ Y) (x) :
    pullD i (singleMap f) (Y.formsD i x) =
      X.formsD i (((NΓ K).map f.op).H i x) := by
  apply (singleD i X).injective
  rw [singleD_pullD, singleD_formsD, singleD_formsD]
  exact Cx.square_H_apply ((dRforms K).naturality _) x

lemma along_formsD (g : T.X ⟶ X.X) (hg : g ≫ X.π = T.π ≫ Sp.map σ) (x) :
    (Along.single _ g hg).pullD i (X.formsD i x) =
      T.formsD i ((Along.pullObj (NΓbase σ) g hg).H i x) := by
  rw [formsD_eq, Along.pullD_fromForms, fromForms_eq_formsD,
    Cx.square_H_apply (Along.pull_single (NΓbase σ) g hg)]
  simp

variable (X) in
/-- Class of a logarithmic differential. -/
def dlogD (u : Γ(X.X, ⊤)ˣ) : (single X).HD 1 :=
  X.formsD 1 (((NΓ K).obj (op X)).cl (X.dlog u))

lemma pullD_dlogD (f : X ⟶ Y) (u : Γ(Y.X, ⊤)ˣ) :
    pullD 1 (singleMap f) (Y.dlogD u) =
      X.dlogD (f.hom.unitMap u) := by
  rw [dlogD, pullD_formsD, Cx.Hom.H_cl _ (cycle_dlog _ _), map_dlog]
  rfl

lemma along_dlog (g : T.X ⟶ X.X) (hg : g ≫ X.π = T.π ≫ Sp.map σ) (u : Γ(X.X, ⊤)ˣ) :
    (Along.pullObj (NΓbase σ) g hg).f 1 (X.dlog u) =
      T.dlog (g.unitMap u) := by
  let f := liftBC _ g hg
  change ((NΓ L).map f.op).f 1 (((NΓbase σ).app (op X)).f 1 (X.dlog u)) = _
  rw [dlog_base, map_dlog]
  change T.dlog (f.hom.unitMap ((X.cart _).hom.unitMap u)) = _
  rw [← Scheme.Hom.comp_unitMap]
  simp [f]

lemma along_dlogD (g : T.X ⟶ X.X) (hg : g ≫ X.π = T.π ≫ Sp.map σ) (u : Γ(X.X, ⊤)ˣ) :
    (Along.single _ g hg).pullD 1 (X.dlogD u) =
      T.dlogD (g.unitMap u) := by
  rw [dlogD, along_formsD, Cx.Hom.H_cl _ (cycle_dlog _ _), along_dlog]; rfl

variable (X)

@[simp] lemma dlogD_one : X.dlogD 1 = 0 := by simp [dlogD, dlog_one]

lemma dlogD_mul (u v : Γ(X.X, ⊤)ˣ) :
    X.dlogD (u * v) = X.dlogD u + X.dlogD v := by simp [dlogD, dlog_mul, cycle_dlog]

lemma dlogD_scalar (u : Γ(Sp K, ⊤)ˣ) :
    X.dlogD (X.π.unitMap u) = 0 := by
  rw [dlogD, show X.dlog (X.π.unitMap u) = 0 from dlog_scalar X u, Cx.cl_zero, map_zero]

end SFT

namespace Gm

variable (K) in
/-- The de Rham class of the logarithmic differential on the multiplicative group. -/
def dlogD : (single (Gm K)).HD 1 :=
  (Gm K).dlogD (coord K)

lemma pullD_dlogD (f : X ⟶ Gm K) :
    pullD 1 (singleMap f) (dlogD K) =
      X.dlogD (f.hom.unitMap (coord K)) :=
  SFT.pullD_dlogD f _

lemma pullD_ofCoord_dlogD (u : Γ(X.X, ⊤)ˣ) :
    pullD 1 (singleMap (ofCoord u)) (dlogD K) = X.dlogD u := by
  rw [pullD_dlogD, ofCoord_coord]

lemma bc_dlogD (σ : K →+* L) :
    (Along.single (Sp.map σ) (cart _).hom (cart _).pb.w).pullD 1 (dlogD K) = dlogD L := by
  rw [dlogD, SFT.along_dlogD, cart_coord, dlogD]

end Gm

end AlgebraicGeometry
