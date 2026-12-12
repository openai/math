module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSP
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

namespace SP

variable (X Y : SP)

theorem geom : GeometricallyConnected X.alg.π :=
  X.alg.π.geometricallyConnected_iff_of_algClosed.mpr X.connected

@[simp] theorem rdim (x : X.alg.X) : X.alg.π.rdim x = X.dim :=
  X.alg.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _ _

theorem prod_good : Smooth (X.alg.prod Y.alg).π ∧ IsProjective (X.alg.prod Y.alg).π ∧
    ConnectedSpace ↥(X.alg.prod Y.alg).X := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have : IsProjective (SFT.snd X.alg Y.alg).hom :=
      MorphismProperty.of_isPullback (P := @IsProjective) (SFT.prod_pb X.alg Y.alg)
        X.projective
    rw [← (SFT.snd X.alg Y.alg).over]
    infer_instance
  · have := X.geom
    exact inferInstanceAs (ConnectedSpace ↥(Limits.pullback X.alg.π Y.alg.π))

def prod : SP where
  alg := X.alg.prod Y.alg
  smooth := (X.prod_good Y).1
  projective := (X.prod_good Y).2.1
  connected := (X.prod_good Y).2.2

abbrev fst : (X.prod Y).alg ⟶ X.alg := SFT.fst ..
abbrev snd : (X.prod Y).alg ⟶ Y.alg := SFT.snd ..

@[simp] theorem dim_prod : (X.prod Y).dim = X.dim + Y.dim := by
  let z := Classical.ofNonempty (α := (X.prod Y).alg.X)
  simpa only [← (X.prod Y).rdim z, X.rdim, Y.rdim] using! SFT.rdim_prod (X := X.alg) (Y := Y.alg) z

theorem projective_id : IsProjective (𝟙 (Sp qbar)) := inferInstance

def base : SP where
  alg := SFT.base _
  smooth := inferInstanceAs (Smooth (𝟙 _))
  projective := projective_id
  connected := inferInstanceAs (ConnectedSpace ↥(Sp qbar))

abbrev toBase : X.alg ⟶ base.alg := SFT.toBase _

@[simp] theorem dim_base : base.dim = 0 :=
  SFT.rdim_base (S := Sp qbar) (Classical.ofNonempty (α := base.alg.X))

end SP

end OAI.NumberTheory.Transcendence.MixedTate.Andre
