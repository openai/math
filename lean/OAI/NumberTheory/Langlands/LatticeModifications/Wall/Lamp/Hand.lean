module

public import OAI.NumberTheory.Langlands.AG.Picked
public import OAI.NumberTheory.Langlands.AG.Affine
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.NoSurplus
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Untint

/-!
# Palette over a finite fibre at an algebraically closed field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k]
  {K : Type} [Field K] [Algebra k K] [IsAlgClosed K]
  {X Z : Space k} {f : Z ⟶ X} {α : Type}
  {p q : palette f α (CommAlgCat.of k K)}

private lemma got {B : CommAlgCat.{0} k} (hB : IsField B)
    (hf : FiniteMap f) {φ : CommAlgCat.of k K ⟶ B}
    {z c} (hz : palette.Picked ((palette f α).map φ p) z c) :
    ∃ w : Z (CommAlgCat.of k K), Z.map φ w = z ∧ palette.Picked p w c := by
  have := hB.isDomain
  obtain ⟨w,e,rfl⟩ := no_surplus hf φ (hz.over.symm.trans ((palette.proj ..).naturality ..))
  exact ⟨w,rfl,(picked_map_iff (Field.toIsField K) hB e.symm φ c).mp hz⟩

lemma cap_iff (hf : FiniteMap f) :
    point p ⊥ ∈ palette.cap f α ↔ ∃ z c, palette.Picked p z c := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,hB,_,_,_,_,h⟩ := palette.exists_picked hc
    obtain ⟨w,_,e⟩ := got hB hf h
    exact ⟨w,c,e⟩
  · rintro ⟨_,_,h⟩
    exact h.cap _

lemma hand_ext (hf : FiniteMap f)
    (e : (palette.proj f α).app p = (palette.proj f α).app q)
    (h : ∀ z c, palette.Picked p z c ↔ palette.Picked q z c) :
    p = q := by
  refine palette.ext_picked e ?_
  intro B hB φ z c
  constructor
  · intro hz
    obtain ⟨w,rfl,hw⟩ := got hB hf hz
    exact ((h w c).mp hw).map φ
  · intro hz
    obtain ⟨w,rfl,hw⟩ := got hB hf hz
    exact ((h w c).mpr hw).map φ

end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
