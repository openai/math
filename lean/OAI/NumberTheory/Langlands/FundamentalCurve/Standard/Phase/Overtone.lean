module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Twin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Listening
public import OAI.NumberTheory.Langlands.FramePull

/-!
# The first Phi component
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ED CategoryTheory Forms
open Canvas

variable {k : Type} [Field k] (R : CommAlgCat.{0} k)

abbrev wing : Bool → (twins R ⟶ R)
  | false => CommAlgCat.ofHom (AlgHom.fst k R R)
  | true => CommAlgCat.ofHom (AlgHom.snd k R R)

lemma left_lc : LCQ.map (wing R false).hom.toRingHom (firstLC R) = 1 := by
  ext p
  rw [LCQ.map_apply]
  exact lc_in _ _ (p.isPrime.one_notMem)

lemma right_lc : LCQ.map (wing R true).hom.toRingHom (firstLC R) = 0 := by
  ext p
  rw [LCQ.map_apply]
  exact lc_out _ _ p.asIdeal.zero_mem

variable [Division] [Division.Laws] [Algebra K0 k] [Points k] [Points.FramesAPI k]
    [Points.FramePull k]

lemma twin_eq {d : Type} [Fintype d] (p : Framed k d R) x :
    (twinFrame p).phi x = firstP (R := R) (p.phi x) := by
  have h : Function.Bijective (fun r j => wing R j r) :=
    ⟨fun _ _ e => Prod.ext (congrFun e false) (congrFun e true),
      fun f => ⟨(f false,f true), by ext (_|_) <;> rfl⟩⟩
  apply (Phi.bijective_pi (wing R) h).1
  funext j
  refine ((twinFrame p).phi_map (wing R j).hom x).symm.trans ?_
  beta_reduce
  rw [firstP,cutP,Phi.map_lcq_smul]
  cases j
  · rw [left_lc,one_smul,← Phi.map_comp]
    exact (Phi.map_id _).symm
  · rw [right_lc,zero_smul]
    change (p.pull (0 : Matrix d d GaussRat)).phi x = _
    simp [Framed.phi_pull]

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
