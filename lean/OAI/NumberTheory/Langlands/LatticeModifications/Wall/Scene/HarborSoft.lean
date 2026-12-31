module

public import OAI.NumberTheory.Langlands.LatticeModifications.Launch

/-!
# Choosing a small close representative
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open MerTune

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {Q : Osc F} {u : C.MerTune Q} {b : ℝ} {N : ℕ}

lemma MerTune.Harbor.soft_rep (h : u.Harbor b N) :
    ∃ v : C.MerTune Q, v.Soft b ∧ v.Harbor b N ∧ v.tail = u.tail ∧
      (∀ i, (v i).string = (u i).string) := by
  choose d hd pd nd using h.dock
  choose v hv ec et using fun i => (u i).string.represent ((d i).tail 0)
    ((hd i).trans (u i).mk_close) (u i).tail
    (fun j => ⟨((u i).string_tail j).symm,
      by rw [← Tags.Framed.post_eq_tail, Tags.Framed.string_post]⟩)
  have t : MerTune.tail v = u.tail := funext fun ⟨i,j⟩ => congrFun (et i) j
  have p i : (MerTune.tail v i).Pole b := by rw [t]; exact h.pole _
  refine ⟨v,⟨h.nonneg, fun i => ?_,fun i j => p ⟨i,j⟩⟩,
    ⟨h.nonneg,fun i => by rw [t]; exact h.balanced i,p,fun i => ?_⟩,t,hv⟩
  · change ((v i).close).Pole b
    rw [ec]; exact pd i _
  · refine ⟨d i,?_,pd i,nd i⟩
    change _ = Coset.mk Q.WB (v i).close
    rw [ec]; rfl


lemma Path.soft_rep
    {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    {x : C.Path A} (h : x.Harbor b N) :
    ∃ y : C.Path A, y.tune.Soft b ∧ y.Harbor b N ∧
      y.strings = x.strings ∧ y.voltage = x.voltage := by
  obtain ⟨v,hs,hv,t,e⟩ := MerTune.Harbor.soft_rep h
  have k z i : (x.strings z i).map (C.toMer F.osc i) = ((v.map (F.eval z)) i).string := by
    rw [x.match_strings,MerTune.map,MerTune.map,Tags.Framed.map_string,Tags.Framed.map_string,e]
  refine ⟨⟨v,x.strings,k⟩,hs,hv,rfl,?_⟩
  funext i z
  unfold Path.voltage MerTune.voltage evalTune
  simp only [tail_map,t]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

