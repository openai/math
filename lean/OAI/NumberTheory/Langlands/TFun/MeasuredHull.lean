module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.Sq.SqBasic
import OAI.NumberTheory.Langlands.FullSub.FullSubExact
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! # Factor through the measured subquotient closure -/

namespace OAI.NumberTheory.Langlands.TFun

open CategoryTheory.Langlands

open scoped Ac
universe u v

variable {C : Ac.{u}} {D : Ac.{v}} [Tensor C] [Tensor D] [Abel D] (F : TFun C D)

private noncomputable def hull : FullSub D where
  mem Y := ∃ X, Nonempty (Sq (F X) Y)
  zero := ⟨0, ⟨.epi _ F.zeroIso.hom_epic⟩⟩
  add := by
    rintro Y Y' ⟨X, ⟨q⟩⟩ ⟨X', ⟨q'⟩⟩
    exact ⟨bip X X', ⟨(Sq.epi _ (F.bipIso X X').hom_epic).seq (q.prod q')⟩⟩

private theorem hull_sq {Y Z} (h : F.hull.mem Y) (q : Sq Y Z) : F.hull.mem Z := by
  obtain ⟨X, ⟨r⟩⟩ := h
  exact ⟨X, ⟨r.seq q⟩⟩

local instance : F.hull.Stable :=
  F.hull.stable_of_chosen
    (fun f h _ => F.hull_sq h (.mono _ f.ker.incl_monic))
    (fun f _ h => F.hull_sq h (.epi _ f.range.proj_epic))

local instance : F.hull.UnitClosed where
  unit := ⟨tUnit C, ⟨.epi _ F.unit.inv_epic⟩⟩

local instance [TensorExact D] : F.hull.MulClosed where
  mul := by
    rintro Y Y' ⟨X, ⟨q⟩⟩ ⟨X', ⟨q'⟩⟩
    exact ⟨_, ⟨.span _ _
      ((q.hi.incl_monic.tensor q'.hi.incl_monic).seq (F.mul X X').hom_monic)
      (q.proj_epic.tensor q'.proj_epic)⟩⟩

private theorem hull_mem (X : C) : F.hull.mem (F X) := ⟨X, ⟨.refl _⟩⟩

private theorem hull_dense : (F.hull.lift F.toAF F.hull_mem).SubquotDense := by
  intro Y
  obtain ⟨X, ⟨q⟩⟩ := Y.2
  exact ⟨X, ⟨q.hi.obj, F.hull_sq (F.hull_mem X) (.mono _ q.hi.incl_monic)⟩,
    q.hi.incl, q.proj, q.hi.incl_monic, q.proj_epic⟩

private theorem hull_sat : F.hull.incl.SaturatedEmbedding := by
  refine .of_closed_sub F.hull.incl_exact F.hull.incl_full F.hull.incl_faithful ?_
  exact fun {X Y} i hi => ⟨⟨Y, F.hull_sq X.2 (.mono i hi)⟩, ⟨.refl _⟩⟩

variable [Measured D]

noncomputable local instance : Measured F.hull.cat where
  len := (len D).precomp F.hull.incl_exact
  faithful _ h := F.hull.incl_faithful.of_map_isZero (len_faithful D _ h)

variable [TensorMeasured D]

local instance : TensorMeasured F.hull.cat where
  len_tObj X Y := len_tObj X.1 Y.1
  len_tUnit' := len_tUnit D

/-- Factor a tensor functor as subquotient dense, then saturated embedding,
through a measured exact tensor category with the inherited lengths. -/
public theorem measured_hull :
    ∃ (H : Ac.{v}) (_ : Abel H) (_ : Tensor H) (_ : Measured H) (_ : TensorMeasured H)
      (G : TFun C H) (I : TFun H D),
      G.SubquotDense ∧ I.SaturatedEmbedding ∧ I.Scales 1 ∧ G.seq I = F := by
  refine ⟨F.hull.cat, inferInstance, inferInstance, inferInstance, inferInstance,
    F.hull.liftT F F.hull_mem, F.hull.inclT, F.hull_dense, F.hull_sat,
    AF.scales_one_iff.mpr ⟨F.hull.incl_exact, fun _ => rfl⟩, ?_⟩
  refine TFun.hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · exact Mor.aid_seq (F.mul X Y).hom
  · exact Mor.aid_seq F.unit.hom

end OAI.NumberTheory.Langlands.TFun
