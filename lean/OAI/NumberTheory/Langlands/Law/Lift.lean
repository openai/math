module

public import OAI.NumberTheory.Langlands.Law.Refit
public import OAI.CategoryTheory.Langlands.BoxAc.LawBox
public import OAI.NumberTheory.Langlands.LawRaw

/-!
# Raw lifts for PP conditions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac.{0}} {I : Type} {A : I → Ac.{0}} [∀ i, Abel (A i)]
variable {U : UFrame I} (P : ULPlan U A) [Serre.Available.{0}]

private theorem take_roof {x y : C} {a b : P.cat}
    (f : Mor (packet x a) (packet y b)) :
    ∃ (w : P.Seq) (e : IsoA (P.q w) a)
      (g : Mor (packet x w) (packet y (P.repr b))),
      (freight C P.q).map g = (BoxAc.box C P.cat).map (aid x) e.hom ≫ₐ f := by
  obtain ⟨n,p,q,rfl⟩ := BoxAc.exists_sum f
  obtain ⟨z,d,r,h,k⟩ := P.common_roof_finite (fun _ => b) q
  let g j := (BoxAc.box C P.Seq).map (p j) (P.raw z b (r j))
  refine ⟨P.repr z,h.iso,∑ j, g j,?_⟩
  rw [AF.map_sum,Mor.seq_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change (BoxAc.box C P.cat).map (p j) (P.map z b (r j)) = _
  rw [← k,← BiAF.map_seq,Mor.aid_seq]
  rfl

namespace Pivot

set_option backward.isDefEq.respectTransparency.types false in
/-- To check Low, enough PP conditions that admit a strict lift. -/
theorem low_of_raw [Tensor P.cat] [P.FiniteMass]
    {F G : AF C P.cat} (v : Pivot F G) (d : ℝ)
    (h : ∀ {a : P.Seq} (W : Binder (packet v.x a)),
      d * len _ (P.q a) ≤ v.expense (W.ferry P.q)) :
    v.Low d := by
  intro a V
  obtain ⟨x,z,i,j,ij⟩ := BoxAc.retract V.dst
  obtain ⟨y,b,s,r,sr⟩ := BoxAc.retract V.aux
  obtain ⟨u,e,l,hl⟩ := take_roof P (V.leg ≫ₐ i)
  obtain ⟨w,o,p,hp⟩ := take_roof P (r ≫ₐ V.var ≫ₐ i)
  let W : Binder (packet v.x u) := ⟨_,_,l,p⟩
  let m := (((BoxAc.box C P.cat).left y).map_isIso o.hom_isIso).iso
  rw [← (len _).iso e]
  refine (h W).trans (le_trans ?_ (v.back_cost V e))
  apply le_of_eq
  refine v.expense_congr _ _ (fun M => ?_)
  refine Binder.pad (V.pullWire e.hom) (W.ferry P.q) i (m.hom ≫ₐ r) (s := s ≫ₐ m.inv) ij ?_ ?_ ?_ (spin M)
  · rw [Mor.seq_assoc,IsoA.inv_hom_seq]
    exact sr
  · rw [← Mor.seq_assoc] at hl
    exact hl
  · rw [Mor.seq_assoc]
    exact hp

end Pivot
end OAI.NumberTheory.Langlands.Law
