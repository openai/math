module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.OrderAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site

/-! # Issuing vouchers by lifting and then ordering -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City S σ T} [C.Flourishes] {i j : C.Site}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

lemma issuing_of [WK.StackAPI R.k] [ChargeAPI R.k]
    (t : T.Warm) (o : C.Honors) : C.Issuing := by
  intro n α e a
  obtain ⟨_,_,i,_⟩ := o (a:=a) 0 n
  obtain ⟨_,_,h,g⟩ := Site.high (C:=C) ⟨_,i⟩ (t a)
  obtain ⟨x,l⟩ := g.lift (α a)
  obtain ⟨_,r,j,s,p,m⟩ := o x n
  refine ⟨_,h.trans r,j,s,p,_,m,congrArg _ ?_⟩
  exact (EO.pull_charge (T.obj _).closed _ (T.strict r) _).symm.trans
    ((congrArg _ (l.trans (e h))).trans (e r))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
