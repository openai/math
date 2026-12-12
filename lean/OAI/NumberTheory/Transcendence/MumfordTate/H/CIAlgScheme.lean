module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgEqns
public import OAI.NumberTheory.Transcendence.Geo.Proj.ZeroIdeal
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelGL
import OAI.NumberTheory.Transcendence.Geo.Point.SubCart
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs

/-!
# Complete intersections: schemes

The scheme defined by a tuple of homogeneous equations; always a closed
subscheme in projective space. `Good` for smooth complete intersections
(expected relative dimension). `ProjEquiv` for projective equivalence
via a matrix (intended over fields).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

variable {P : Format} {R : Type} [CommRing R] (f : Eqns P R)

local notation "PP" => PSpace.rel P.J (Sp R)

@[expose] def idealSheaf : (PP).X.IdealSheafData :=
  PSpace.zeroIdeal f (fun i => ⟨_, f.homog i⟩)

/-- Closed subscheme in projective space defined by f. -/
def scheme : SchFT R :=
  (PP).closedSub f.idealSheaf

def ι : f.scheme ⟶ PP :=
  (PP).closedImm f.idealSheaf

instance : IsClosedImmersion f.ι.hom := by
  unfold ι scheme
  infer_instance

instance : Mono f.ι := by
  unfold ι scheme
  infer_instance

theorem ker_ι : f.ι.hom.ker = f.idealSheaf := (PP).ker_closedImm _

instance : IsProjective f.scheme.π :=
  (PSpace.isProjective_iff_rel _).mpr ⟨P.J, inferInstance, f.ι, inferInstance⟩

instance : IsProper f.scheme.π := IsProjective.isProper (f := f.scheme.π)

/-- f cuts out a smooth complete intersection. -/
structure Good : Prop where
  smooth : Smooth f.scheme.π
  rdim : ∀ x, f.scheme.π.rdim x = P.m

/-- g identifies the two subschemes. Acts on column vectors from
the scheme of f to the scheme of f'. -/
@[expose] def Lift (f' : Eqns P R) (g : GL P.J R) : Prop :=
  ∃ e : f.scheme ≅ f'.scheme, f.ι ≫ PSpace.relGL g = e.hom ≫ f'.ι

/-- Projective equivalence. -/
@[expose] def ProjEquiv (f' : Eqns P R) : Prop :=
  ∃ g, f.Lift f' g

variable {A : Type} [CommRing A] (a : R →+* A) {f' : Eqns P A}

theorem idealSheaf_map (h : f.map a = f') :
    f'.idealSheaf = f.idealSheaf.comap (PSpace.relCart P.J (Sp.map a)).hom := by
  subst h
  exact PSpace.zeroIdeal_map _ _ _ _ _ fun _ => rfl

def cart (h : f.map a = f') : SFT.Cart (Sp.map a) f'.scheme f.scheme :=
  (PSpace.relCart P.J _).closedSub _ _ (f.idealSheaf_map a h)

theorem comm_cart (h : f.map a = f') :
    (f.cart a h).Comm (PSpace.relCart P.J (Sp.map a)) f'.ι f.ι :=
  (PSpace.relCart P.J _).comm_closedImm _

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
