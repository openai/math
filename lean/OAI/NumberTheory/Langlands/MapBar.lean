module

public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.ClosureHom.Open
public import Mathlib.GroupTheory.Index
import OAI.NumberTheory.Langlands.RingHom.Continuous

/-!
# Chosen embeddings on closures of completions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]

namespace Place

variable {v : Place F} {w : Place L} (f : F →+* L) (h : w.restrict f = v)

/-- Chosen lift of the induced map on completions. -/
def mapBar (h : w.restrict f = v) : ClosureHom v.Comp w.Comp :=
  ClosureHom.of (map f h)

theorem mapBar_base : (mapBar f h).base = map f h := rfl

theorem mapBar_isometry : Isometry (mapBar f h).base := isometry_map f h

theorem mapBar_finite : (mapBar f h).base.Finite :=
  RingHom.finite_of_continuous_local _ (mapBar_isometry f h).continuous

instance : (mapBar f h).galMap.toMonoidHom.range.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient
    (H := ((mapBar f h).openRange (mapBar_finite f h)).toSubgroup)

end Place

namespace FinPlace

variable {v : FinPlace F} {w : FinPlace L} (f : F →+* L) (h : w.restrict f = v)

/-- `Place.map`, finite place version. -/
@[instance_reducible]
def map (h : w.restrict f = v) : v.Comp →+* w.Comp :=
  Place.map (v := v.toPlace) (w := w.toPlace) f (congrArg Place.finite h)

theorem isometry_map : Isometry (map f h) :=
  Place.isometry_map _ _

@[simp] theorem map_algebraMap (x : F) :
    map f h (algebraMap F _ x) = algebraMap L _ (f x) :=
  Place.map_algebraMap ..

/-- `Place.mapBar`, finite place version. -/
@[instance_reducible]
def mapBar (h : w.restrict f = v) : ClosureHom v.Comp w.Comp :=
  Place.mapBar (v := v.toPlace) (w := w.toPlace) f (congrArg Place.finite h)

theorem mapBar_base : (mapBar f h).base = map f h := rfl

theorem mapBar_isometry : Isometry (mapBar f h).base := isometry_map f h

theorem mapBar_finite : (mapBar f h).base.Finite :=
  Place.mapBar_finite ..

set_option backward.isDefEq.respectTransparency.types false in
instance : (mapBar f h).galMap.toMonoidHom.range.FiniteIndex := by
  unfold mapBar; infer_instance

end FinPlace

end OAI.NumberTheory.Langlands
