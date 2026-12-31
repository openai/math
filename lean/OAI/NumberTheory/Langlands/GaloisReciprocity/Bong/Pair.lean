module

public import OAI.NumberTheory.Langlands.WD.WDIndBasic
public import OAI.NumberTheory.Langlands.WD.MapOps
public import OAI.NumberTheory.Langlands.WDTwist
import OAI.NumberTheory.Langlands.FRep.InductionScalar

/-! # Induction of WD pairs commutes with coefficient maps -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open WeilDegree

variable {k l W W' : Type} [Field k] [Field l] [CharZero k] [CharZero l]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {f : W →* W'} [f.range.FiniteIndex] (hc : Compatible f) (ho : IsOpenMap f)

lemma map_ind (hi : Function.Injective f) (σ : k →+* l) (D : WD k W) :
    ((D.ind _ hc ho).map σ).Iso ((D.map σ).ind _ hc ho) := by
  let I := D.ind _ hc ho
  let e := D.r.mapIndEquiv σ hi
  refine ⟨e, (D.map σ).map_N_ind (I.map σ) _ hc ho e.toIntertwiningMap ?_⟩
  let ev := (D.map σ).r.indEval f 1
  change ∀ x, ev (e ((I.map σ).N x)) = (D.map σ).N (ev (e x))
  have ej (x) : ev (e (I.toMap σ x)) = D.toMap σ (D.r.indEval f 1 x) :=
    D.r.indEval_toMap σ hi x 1
  intro x
  induction x using (I.isBC_toMap σ).inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | smul _ _ hx => simp only [_root_.map_smul, hx]
  | mem x =>
    rw [I.N_toMap, ej, ej, D.N_toMap]
    congr 1
    exact (D.indCounit _ hc ho).map_N x


private lemma twist (a : ℂ) (D : WD ℂ W) :
    (D.twist a).Iso (((1 : WD ℂ W).twist a).tensor D) := by
  rw [WD.twist_tensor]
  exact D.one_tensor.symm.twist a

lemma twist_ind (a : ℂ) (D : WD ℂ W) :
    ((D.ind _ hc ho).twist a).Iso ((D.twist a).ind _ hc ho) := by
  refine ((twist a _).trans (D.tensor_ind _ _ hc ho)).trans ?_
  rw [WD.comp_twist]
  exact (twist a D).symm.ind _ hc ho

lemma twist_pi {ι : Type} [Finite ι] (a : ℂ) (D : ι → WD ℂ W) :
    (WD.pi D).twist a = WD.pi (fun i => (D i).twist a) :=
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

