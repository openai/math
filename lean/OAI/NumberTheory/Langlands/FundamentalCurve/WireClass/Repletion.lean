module

public import OAI.NumberTheory.Langlands.PointDeck
public import OAI.NumberTheory.Langlands.Sq.Sq
import OAI.NumberTheory.Langlands.TensorSq
import OAI.NumberTheory.Langlands.SegmentSat
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.StageClear
import OAI.NumberTheory.Langlands.SatArrow

/-!
# Generating wires

Restricting wires after repletion by clear intervals still counts as taking
the horizontal category built from the original wires. (All scoped horizontal
cuts, resolution properties including interval generation, not reliance
on a particular presentation of a constructed category.)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.NeutralTensor]
    {C : Ac.{0}} [Tensor C] (F : TFun C R.N)



/-- Replete by clear intervals. -/
def replete : WireClass R where
  OK A := ∃ h : A.Neutral, ∃ X, Nonempty (Sq (F X) h.inN)
  neutral := Exists.fst
  zero := ⟨.zero R, 0, ⟨.epi 0 (by rintro _; exact ⟨0,Subsingleton.elim (α := El (0 : R.N)) _ _⟩)⟩⟩
  add := by
    rintro _ _ ⟨a,X,⟨p⟩⟩ ⟨b,Y,⟨q⟩⟩
    exact ⟨a.bip b,bip X Y,⟨(Sq.epi _ (F.bipIso _ _).hom_epic).seq (p.prod q)⟩⟩
  unit := ⟨NeutralTensor.unit, _, ⟨.epi _ F.unit.inv_epic⟩⟩
  tensor := by
    rintro _ _ ⟨a,X,⟨p⟩⟩ ⟨b,Y,⟨q⟩⟩
    exact ⟨a.tensor b,X ⊗ₒ Y,⟨(Sq.epi _ (F.mul _ _).inv_epic).seq (p.tensor q)⟩⟩
  sub := by
    rintro _ _ ⟨b,X,⟨p⟩⟩ a i hi
    exact ⟨a,X,⟨p.seq (.mono i hi)⟩⟩
  quot := by
    rintro _ _ ⟨a,X,⟨p⟩⟩ b i hi
    exact ⟨b,X,⟨p.seq (.epi i hi)⟩⟩



/-- Original wire functor through this repletion. -/
def includeReplete : TFun C (replete F).N :=
  (replete F).fullSub.liftT (F.seq R.nInclT)
    (fun X => ⟨R.neutral_ofN (F X), X, ⟨Sq.refl (F X)⟩⟩)

theorem replete_dense : (includeReplete F).toAF.SubquotDense := by
  rintro ⟨A,n,X,⟨q⟩⟩
  have h : (replete F).OK (R.ofN q.hi.obj) :=
    ⟨R.neutral_ofN _, X, ⟨.mono _ q.hi.incl_monic⟩⟩
  exact ⟨X,h.inN,q.hi.incl,q.proj,q.hi.incl_monic,q.proj_epic⟩

/-- Precomposition on a stage with dense wires preserves generation. -/
theorem generates {W : WireClass R} {U : R.wires.Sub} (I : TFun C W.N)
    (d : I.toAF.SubquotDense) (h : (W.horiz U false).Valid false) :
    (I.seq (W.deck U).F).FormGenerates false := by
  let S := W.deck U
  let E := S.F.toAF.seq S.H.gen
  have ex : E.Exact := (S.exact_wires.seq S.H.exact).of_iso (S.H.genericIso.pre S.F.toAF)
  constructor
  · intro X
    obtain ⟨Y,U,i,p,hi,hp⟩ := h.generates.generic X
    obtain ⟨Z,V,j,q,hj,hq⟩ := d Y
    let r := (Sq.span _ _ (ex.map_monic hj) (ex.map_epic hq)).seq (.span i p hi hp)
    exact ⟨Z,_,_,_,r.hi.incl_monic,r.proj_epic⟩

  · intro X M
    obtain ⟨Y,b⟩ := h.generates.interval M
    obtain ⟨Z,V,j,q,hj,hq⟩ := d Y
    have : IsBundle (S.wires j.range.quot) := (S.F.bundle _).isBundle
    have cj := (S.exact_wires ⟨hj,j.exact_range,j.range.proj_epic⟩).satMono
    have cq := S.exact_wires.map_epic hq
    have left := ((S.F.bundle V).segment_map_mono (S.F.bundle (I Z))
      _ (ex.map_monic hj)).mpr cj
    have right := ((S.F.bundle V).segment_map_epi (S.F.bundle Y)
      _ (ex.map_epic hq)).mpr cq
    exact ⟨Z,left.interval.trans (right.interval.trans b)⟩

theorem originalGenerates [ResolutionAPI false] (U : R.wires.Sub) :
    ((includeReplete F).seq ((replete F).deck U).F).FormGenerates false :=
  generates _ (replete_dense F) ((replete F).horiz_valid _ _ (by simp))

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
