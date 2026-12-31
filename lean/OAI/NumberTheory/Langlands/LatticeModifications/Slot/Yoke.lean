module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AxisRead
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# Tying the pair of axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open FundamentalCurve WireSys

/-- An exhaustive pair of axes. -/
structure Yoke {J : Type} (i y : J) : Prop where
  ne : i ≠ y
  cover (j : J) : j = i ∨ j = y

namespace Yoke

variable {B : Base} [B.R.NeutralTensor]
variable {J : Type} [Finite J] {i y : J} (h : Yoke i y) (T : Tower B)
  [T.ProductLaws]
variable {X : B.R.N}

include h

lemma at_i {x : (T.prod J).pred X} (hx : (T.const y).mem x) :
    ∃ a, T.axis i a = x := by
  change (T.axis i).range.mem x
  rw [T.mem_axis_range]
  intro j hj
  rwa [(h.cover j).resolve_left hj]

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

lemma exists_tie (z : T.Z) :
    ∃ f : (T.prod J).Spec T.unary, ∀ {X} (x : (T.prod J).pred X),
      T.axis i (f.sp x) = T.residue y i z x := by
  have ht := (T.diagLaws h.ne).tangent z
  let g : (T.prod J).Spec (T.prod J) :=
    { ht.obs.toSpMap with rk_sp := ht.rank, sp_cyl Y _ x := ht.cyl Y x }
  exact g.exists_lift (T.axis i) (fun x => h.at_i T (ht.mem x))

def tie (z : T.Z) := (h.exists_tie T z).choose

variable {T}

theorem axis_tie (z : T.Z) (x : (T.prod J).pred X) :
    T.axis i ((h.tie T z).sp x) = T.residue y i z x :=
  (h.exists_tie T z).choose_spec x

theorem tie_i (z : T.Z) (x : T.unary.pred X) : (h.tie T z).sp (T.axis i x) = x := by
  apply (T.axis i).injective
  rw [axis_tie]
  exact ((T.diagLaws h.ne).tangent z).fixed (T.axis_const h.ne.symm x)

theorem tie_y (z : T.Z) (x : T.unary.pred X) :
    (h.tie T z).sp (T.axis y x) = T.D.action.act z x := by
  apply (T.axis i).injective
  rw [axis_tie, (T.diagLaws h.ne).residue_axis]

theorem tie_act (v : J → T.Z) (z : T.Z) (x : (T.prod J).pred X) :
    (h.tie T ((v y)⁻¹ * z * v i)).sp (T.act v x) =
    T.D.action.act (v i) ((h.tie T z).sp x) := by
  apply (T.axis i).injective
  rw [axis_tie, ← T.act_axis, axis_tie, (T.diagLaws h.ne).residue_act]

variable (L : T.Lock)

lemma exists_fold (z : T.Z) :
    ∃ f : (L.prod J).Spec L.unary, ∀ {X} (x : (L.prod J).pred X),
      L.unarySub.incl (f.sp x) = (h.tie T z).sp ((L.prodSub J).incl x) := by
  refine ((h.tie T z).comp (L.prodSub J).incl.spec).exists_lift _ ?_
  intro X x
  refine ⟨⟨_, ?_⟩, rfl⟩
  change L.unarySub.mem ((h.tie T z).sp ((L.prodSub J).incl x))
  rw [← L.axis_mem i, axis_tie]
  exact L.residue_mem h.ne z x.property

def fold (z : T.Z) := (h.exists_fold L z).choose

theorem incl_fold (z : T.Z) (x : (L.prod J).pred X) :
    L.unarySub.incl ((h.fold L z).sp x) = (h.tie T z).sp ((L.prodSub J).incl x) :=
  (h.exists_fold L z).choose_spec x

theorem fold_i (z : T.Z) (x : L.unary.pred X) : (h.fold L z).sp (L.axis i x) = x := by
  apply L.unarySub.incl.injective
  rw [incl_fold, L.incl_axis, tie_i]

theorem fold_y (z : T.Z) (x : L.unary.pred X) :
    (h.fold L z).sp (L.axis y x) = L.shift z x := by
  apply L.unarySub.incl.injective
  rw [incl_fold, L.incl_axis, tie_y, L.incl_shift]

theorem fold_act (v : J → T.Z) (z : T.Z) (x : (L.prod J).pred X) :
    (h.fold L ((v y)⁻¹ * z * v i)).sp (L.act v x) =
    L.shift (v i) ((h.fold L z).sp x) := by
  apply L.unarySub.incl.injective
  rw [incl_fold, L.incl_act, L.incl_shift, incl_fold, tie_act]

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
