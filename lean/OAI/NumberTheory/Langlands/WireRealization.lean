module

public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Realization and extension theorems for independent wire systems (interface)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

/-- Independent wire systems as full cut systems. -/
class HasWireRealizations : Prop where
  exists_wire_realization {C : Ac.{u}} [Tensor C] (S : WireSys C) [S.Independent] :
    ∃ (D : Ac.{u}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
      (F : TFun C D) (e : S.Emb F.wireSys), F.SubquotDense ∧ e.Surjective

/-- Embeddings induced by functors (up to specified natural isomorphism). -/
class HasWireExtensions : Prop where
  exists_wire_extension {C D E : Ac.{u}} [Tensor C]
      [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
      [Abel E] [Tensor E] [Measured E] [TensorMeasured E]
      {F : TFun C D} {G : TFun C E}
      (h : F.SubquotDense) (e : F.wireSys.Emb G.wireSys) :
    ∃ (H : TFun D E) (i : TI (F.seq H) G), H.Scales 1 ∧
      ∀ {X} (p : F.wireSys.pred X), (i.app X).hom.push (H.sub p) = e p

namespace WireSys
export HasWireRealizations (exists_wire_realization)
end WireSys

namespace AF.SubquotDense
export HasWireExtensions (exists_wire_extension)
end AF.SubquotDense

end OAI.NumberTheory.Langlands
