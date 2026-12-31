module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.Classify
import OAI.NumberTheory.Langlands.AG.GD.Action.Shunt
import OAI.NumberTheory.Langlands.LatticeModifications.EdgeJet
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.AG.Integrate

/-! The step integration law. We get even the product with values in
the input coefficient ring, by comparing ends over perfect affine tests. -/

public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
  {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w v : List (Step n E)} {Y Z : Space k}

private lemma sumOut_int {f : Y ⟶ Z} (h : BProper f) (α : Op f) :
    sumOut α = α.integral 1 := by
  rw [Op.integral_def,A.one_def,Op.thenAs_unit _ h.rep]; rfl

variable [Finite E] [JetAcyclic p k n E]
  [Orientation k] [AffineHomotopyAPI k]

lemma sameEnds (w : List (Step n E)) (α : A (latSpace p k n E)) :
    A.pull (chain.tgt p k w) α = A.pull (chain.src p k w) α := by
  apply A.ext
  intro T _ u x
  obtain ⟨S,_,f,hf⟩ := spec_basis p T
  suffices A.pull u (A.pull (chain.tgt ..) α) = A.pull u (A.pull (chain.src ..) α) by
    simpa [A.cap_pull] using congrArg (fun γ => A.cap (𝟙 T) γ x) this
  refine (hf.bijective (.id _) (.id_vert f)).injective (show A.pull _ _ = A.pull _ _ from ?_)
  obtain ⟨j,e,g⟩ := chain.exists_jet (f ≫ u) (1 : ℕ)
  rw [← A.pull_comp, ← A.pull_comp, ← A.pull_comp, ← A.pull_comp, ← e, ← g]
  let P := GD.Action.trivial (isoJet.gd p k n E (1 : ℕ))
  exact P.pull_shunt (j ≫ isoJet.src ..) j rfl (JetAcyclic.acyclic zero_lt_one).src α

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

lemma product_over_input (py : BProper Y.toPt) (pz : BProper Z.toPt)
    (α : Op (source p w Y)) (β : Op (source p v Z)) :
    sumOut (insertSteps α β) = sumOut α * sumOut β := by
  have l : BProper (source p w Y) := (auxiliary py _).comp (chain.src_proper ..)
  have r : BProper (source p v Z) := (auxiliary pz _).comp (chain.src_proper ..)
  have s := double (chain.isPullback p k w v).flip Y Z
  have b := r.base s
  have both : BProper (source p (w ++ v) (Y ×ₛ Z)) := b.comp l
  have e : sumOut (β.base s) = A.pull (source p w Y) (sumOut β) := by
    rw [sumOut_base r s,A.pull_comp,sameEnds,← A.pull_comp]
  erw [sumOut_int both,insertSteps,Op.integral_thenAs _ _ l b,← sumOut_int b,e,
    ← mul_one (A.pull _ _),Op.integral_pull_mul _ l, ← sumOut_int l,mul_comm]

variable [Good (pt k)] [CycleAPI k] [ChowPointAPI k]

lemma product (py : BProper Y.toPt) (pz : BProper Z.toPt)
    (α : Op (source p w Y)) (β : Op (source p v Z)) :
    scalar (insertSteps α β) = scalar α * scalar β := by
  let f := A.pull (latSpace.stdHom p k n E)
  change number (f (sumOut (insertSteps α β))) = number (f (sumOut α)) * _
  rw [product_over_input py pz,map_mul]
  conv => lhs; rw [← number_spec (f (sumOut α)),smul_mul_assoc,one_mul,map_smul]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
