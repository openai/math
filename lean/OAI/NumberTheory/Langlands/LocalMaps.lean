module

public import OAI.NumberTheory.Langlands.ParamFamily.Defs
public import OAI.NumberTheory.Langlands.TensorIndBasic
public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
import OAI.NumberTheory.Langlands.MapBar

/-!
# Restriction, induction and tensor induction of actual parameter families

Uses an arbitrary system of local embeddings over a given number field embedding.
-/

@[expose] public noncomputable section

open NumberField
open scoped Classical

namespace OAI.NumberTheory.Langlands

open Langlands

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] (f : F →+* E)

namespace LocalMaps

abbrev FinFiber (v : FinPlace F) := {w : FinPlace E // w.restrict f = v}

abbrev InfFiber (v : InfinitePlace F) := {w : InfinitePlace E // w.comap f = v}

end LocalMaps

open Langlands.LocalMaps

structure LocalMaps where
  finite (v) (w : FinFiber f v) : ClosureHom v.Comp w.val.Comp
  infinite (v) (w : InfFiber f v) : ClosureHom v.Comp w.val.Comp
  cont_fin (v w) : Continuous (finite v w).base
  cont_inf (v w) : Continuous (infinite v w).base
  comm_fin (v w x) : (finite v w).base (algebraMap F _ x) = algebraMap E _ (f x)
  comm_inf (v w x) : (infinite v w).base (algebraMap F _ x) = algebraMap E _ (f x)

namespace LocalMaps

private theorem arch (v) (w : InfFiber f v) :
    (Place.infinite w.val).restrict f = Place.infinite v :=
  congrArg Place.infinite w.property

theorem nonempty : Nonempty (LocalMaps f) :=
  ⟨{
    finite _ w := FinPlace.mapBar f w.property
    infinite v w := Place.mapBar f (arch f v w)
    cont_fin _ w := (FinPlace.mapBar_isometry f w.property).continuous
    cont_inf v w := (Place.mapBar_isometry f (arch f v w)).continuous
    comm_fin _ w x := FinPlace.map_algebraMap f w.property x
    comm_inf v w x := Place.map_algebraMap f (arch f v w) x
  }⟩

instance : Inhabited (LocalMaps f) := ⟨Classical.choice (nonempty f)⟩

variable {f} (b : LocalMaps f)

abbrev weilFin (v) (w : FinFiber f v) :
    LocalWeil w.val.Comp →ₜ* LocalWeil v.Comp :=
  LocalWeil.map (b.finite v w) (b.cont_fin v w)

abbrev mapFin (v) (w : FinFiber f v) :
    LocalWeil w.val.Comp × SU2 →ₜ* LocalWeil v.Comp × SU2 :=
  (b.weilFin v w).prodMap (.id SU2)

abbrev mapInf (v) (w : InfFiber f v) :
    LocalWeil w.val.Comp →ₜ* LocalWeil v.Comp :=
  LocalWeil.map (b.infinite v w) (b.cont_inf v w)

theorem good_weilFin (v w) : Param.GoodInd (b.weilFin v w) :=
  ⟨LocalWeil.isOpenEmbedding_map .., inferInstance⟩

theorem good_mapFin (v w) : Param.GoodInd (b.mapFin v w) :=
  (b.good_weilFin v w).prodMap .id

theorem good_mapInf (v w) : Param.GoodInd (b.mapInf v w) :=
  ⟨LocalWeil.isOpenEmbedding_map .., inferInstance⟩

end LocalMaps

namespace ParamFamily

variable {f} (b : LocalMaps f)

def bc (P : Actual F) : Actual E where
  dim := P.dim
  finite w := (P.finite _).comp (b.mapFin (w.restrict f) ⟨w, rfl⟩)
  infinite w := (P.infinite _).comp (b.mapInf (w.comap f) ⟨w, rfl⟩)

def ind (Q : Actual E) : Actual F where
  dim := f.degree * Q.dim
  finite v := ∑ w : FinFiber f v, (Q.finite w.val).ind (b.mapFin v w)
  infinite v := ∑ w : InfFiber f v, (Q.infinite w.val).ind (b.mapInf v w)

def tind (Q : Actual E) : Actual F where
  dim := Q.dim ^ f.degree
  finite v := ∏ w : FinFiber f v, (Q.finite w.val).tind (b.mapFin v w)
  infinite v := ∏ w : InfFiber f v, (Q.infinite w.val).tind (b.mapInf v w)

end ParamFamily

end OAI.NumberTheory.Langlands
