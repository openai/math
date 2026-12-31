module

public import OAI.CategoryTheory.Langlands.TensorResolveAPI.ResolveAPI
import OAI.NumberTheory.Langlands.AF.Resolves.Extend
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.AF.Resolves.Naturals
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.FunctorStrict

/-!
# Resolution with compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

section

variable {B : Ac} {C : Ac} {D : Ac}
  [Tensor B] [Tensor C] [Tensor D] [Abel D] [TensorRightExact D]
  {i : TFun B C} {F G : TFun C D}

/-- Upgrade to a TI if this holds on a testing functor supplying epimorphisms. -/
theorem TI.of_pre (p : AI F.toAF G.toAF) (q : TI (i.seq F) (i.seq G))
    (h : ∀ X, p.app (i X) = q.app X)
    (he : ∀ X : C, ∃ Y, ∃ a : Mor (i Y) X, (F.map a).Epic) :
    ∃ t : TI F G, t.toAI = p := by
  have hb (X Y : B) :
      (F.mul (i X) (i Y)).hom ≫ₐ (p.app _).hom =
        (p.app _).hom ⊗ₐ (p.app _).hom ≫ₐ (G.mul _ _).hom := by
    apply (G.map_isIso (i.mul X Y).hom_isIso).cancel_right.mp
    rw [Mor.seq_assoc, ← p.natural, ← Mor.seq_assoc, h, h, h, Mor.seq_assoc (_ ⊗ₐ _)]
    exact q.mul X Y
  refine ⟨{ toAI := p, mul := ?_, unit := ?_ },rfl⟩

  · intro X Y
    obtain ⟨_,x,hx⟩ := he X
    obtain ⟨_,y,hy⟩ := he Y
    apply (hx.tensor hy).cancel.mp
    rw [← Mor.seq_assoc, F.mul_nat, Mor.seq_assoc, p.natural, ← Mor.seq_assoc, hb,
      Mor.seq_assoc, ← G.mul_nat, ← Mor.seq_assoc, tMap_seq_tMap,
      ← p.natural, ← p.natural, tMap_seq, Mor.seq_assoc]
  · apply (G.map_isIso i.unit.hom_isIso).cancel_right.mp
    rw [Mor.seq_assoc, ← p.natural, ← Mor.seq_assoc, h]
    exact q.unit

theorem AF.Resolves.lift_ti [Abel C] (hi : i.Resolves)
    (hF : F.toAF.RightExact) (hG : G.toAF.RightExact)
    (q : TI (i.seq F) (i.seq G)) :
    ∃ t : TI F G, ∀ X, t.app (i X) = q.app X := by
  obtain ⟨p,h⟩ := (hi.naturals D).lift_iso hF hG q.toAI
  obtain ⟨t,rfl⟩ := TI.of_pre p q h fun X =>
    let ⟨_,_,hx⟩ := hi.cover X; ⟨_,_,hF.map_epic hx⟩
  exact ⟨t,h⟩

end

namespace AF.Resolves

open CategoryTheory.Langlands

section

variable {B : Ac} {C : Ac} {D : Ac} {E : Ac}
  [Abel C] [Abel D] [Abel E]

/-- Exact lifting through resolution compatible with a prescribed functor. -/
theorem lift_exact_over
    {i : AF B C} {H : AF B D} {s : AF D E} {g : AF C E}
    (hi : i.Resolves) (hH : i.RelExact H)
    (hs : s.RightExact) (hg : g.RightExact)
    (q : AI (H.seq s) (i.seq g)) :

    ∃ n : AF C D, n.Exact ∧ ∃ k : AI (i.seq n) H,
      ∃ e : AI (n.seq s) g, ∀ X, e.app (i X) = (s.iso (k.app X)).trans (q.app X) := by
  obtain ⟨n,hn,⟨k⟩⟩ := hi.lift_exact hH
  obtain ⟨e,h⟩ := (hi.naturals E).lift_iso (hn.rightExact.seq hs) hg ((k.post s).trans q)
  exact ⟨n,hn,k,e,h⟩

end

variable {B C D E : Ac.{0}} [Abel C] [Abel D] [Abel E]
  [Tensor B] [Tensor C] [Tensor D] [Tensor E]
  [TensorRightExact C] [TensorRightExact D] [TensorRightExact E]

/-- Exact tensor lifting through resolution compatible with a prescribed functor. -/
theorem lift_exact_over_t [TensorResolveAPI]
    {i : TFun B C} {H : TFun B D} {s : TFun D E} {g : TFun C E}
    (hi : i.Resolves) (hH : i.RelExact H.toAF)
    (hs : s.toAF.RightExact) (hg : g.toAF.RightExact)
    (q : TI (H.seq s) (i.seq g)) :
    ∃ n : TFun C D, n.toAF.Exact ∧ ∃ k : TI (i.seq n) H,
      ∃ e : TI (n.seq s) g, ∀ X, e.app (i X) = (s.iso (k.app X)).trans (q.app X) := by
  obtain ⟨n,hn,⟨k⟩⟩ := hi.lift_exact hH
  obtain ⟨m,k,-⟩ := TensorResolveAPI.promote hi hn.rightExact k (i := i) (F := H)
  let p := ((k.post s).copyEnds (TFun.seq_assoc ..) rfl).trans q

  obtain ⟨e,h⟩ := hi.lift_ti (hn.rightExact.seq hs) hg p
  exact ⟨m.promote,hn,k,e,h⟩

end AF.Resolves
end OAI.NumberTheory.Langlands
