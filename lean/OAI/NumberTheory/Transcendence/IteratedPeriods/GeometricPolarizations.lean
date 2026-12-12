module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricWeights
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Pure
import OAI.NumberTheory.Transcendence.Groups.RSys.Readable

/-!
# Descent of geometric polarizations

Adjoin the Galois operators to the Hodge action before constructing a
polarization graph. Stability under those operators descends its
de Rham realization to the coefficient field.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups RSys PeriodRelations.Adelic.Polarization

variable {n : Type} [DecidableEq n] [Fintype n] {K : IntermediateField ℚ ℂ}
  {X : RSys K HT n}

private def withGeneratorAction (X : RSys K HT n) : RSys ⊤ (Gen K HT) n where
  P := 1
  T := X.gen

private theorem withGeneratorAction_reads (X : RSys K HT n) : Reads id (withGeneratorAction X) X :=
  ⟨fun _ => rfl⟩

private theorem withGeneratorAction_goodWeights (h : X.GoodWeights id) : (withGeneratorAction X).GoodWeights Sum.inl where
  mhs := by
    obtain ⟨M,u⟩ := h.mhs
    exact ⟨M, u.act,fun _ => definedOver_top _⟩
  isSub_W w :=
    ⟨(h.isSub_W w).defined, definedOver_top _, (h.isSub_W w).stable_gen⟩

private theorem polarizable_withGeneratorAction {i : HT} {Y : RSys ⊤ (Gen K HT) n} (h : Reads id Y X)
    {a : RSys ⊤ (Gen K HT) Unit} {b : RSys K HT Unit} (ht : Reads id a b)
    (p : X.Polarizable i b) :
    Y.Polarizable (.inl i) a := by
  obtain ⟨B, g⟩ := p
  exact ⟨B, {
    isHom := {
      rat := g.isHom.rat
      rat_dR := isRationalPoint_top _
      comm j := by
        rw [← id_eq j, h.read, (h.dual.lineTwist ht).read]
        exact g.isHom.gen_comm j
    }
    posDef := by
      rw [← id_eq (.inl i : Gen K HT), h.inl]
      exact g.posDef
  }⟩

private theorem exists_invariant_polarizationGraph [GeometricWeightTheory] (h : GeometricSystem K X) (w : ℤ) :
    ∃ L, Dyed (withGeneratorAction X) Sum.inl (withGeneratorAction (archTate K)) w L := by
  have ht : (withGeneratorAction (archTate K)).TateAction Sum.inl := archTate_tateAction K
  apply exists_dyed (withGeneratorAction_goodWeights (GeometricSystem.goodWeights h)) ht
  intro a Y hs hw
  obtain ⟨U, hU, hsU⟩ := (withGeneratorAction_reads X).subquotient hs
  have hp : U.PureWeight id w := fun z => (hU.inl _).symm.trans (hw z)
  exact polarizable_withGeneratorAction hU ((withGeneratorAction_reads _).linePow _) (GeometricSystem.polarizable (GeometricSystem.subquotient h hsU) hp)

/-- A geometric system has a polarizing subspace whose de Rham form descends to the field of definition. -/
theorem exists_polarizing_subspace_definedOver [GeometricWeightTheory] {X : Sky n} (h : GeometricSystem K (X.restrict K id)) (w : ℤ) :
    ∃ L, Paint w (X.W id (w-1)) (X.W id w) X.T L ∧
      DefinedOver K (SetLike.coe (prism w X L)) := by
  obtain ⟨L, d⟩ := exists_invariant_polarizationGraph h w
  have hD := d.descend (withGeneratorAction_reads _) (withGeneratorAction_reads _)
  rw [gl1_archTate_P] at hD
  exact ⟨L, d.toPaint, hD⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
