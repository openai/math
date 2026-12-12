module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Betti.SubExcise
import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-! # Repeated markings via a cylinder -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace AlgebraicGeometry.SFT

variable {k : Type} [Field k] {X : SchFT k} {I : Type} [Finite I]

lemma section_inj_field (f g : base (Sp k) ⟶ X) {x : Sp k}
    (h : f.hom x = g.hom x) : f = g := by
  obtain rfl : x = IsLocalRing.closedPoint k := Subsingleton.elim ..
  exact X.sectionEquiv.symm.injective (X.support_injective h)

lemma closed_mark_field {d : I → (base (Sp k) ⟶ X)} (hd : Injective d) :
    IsClosedImmersion (markMap d).hom := by
  have := stalks_mark d
  constructor
  rw [Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap]
  refine ⟨(markMap d).hom.continuous, ?_, closedMap_mark d⟩
  intro x y h
  obtain ⟨i,x,rfl⟩ := mark_cases _ x
  obtain ⟨j,y,rfl⟩ := mark_cases _ y
  obtain rfl := Subsingleton.elim x y
  have he : (d i).hom x = (d j).hom x := by
    rw [← markIn_markMap d i, ← markIn_markMap d j]
    exact h
  rw [hd (section_inj_field _ _ he)]

lemma markAffine [Infinite k] (d : I → (base (Sp k) ⟶ X)) :
    ∃ p : I → (base (Sp k) ⟶ X.prod (A1 k)),
      Injective p ∧ ∀ i, p i ≫ fst X (A1 k) = d i := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let a := fun i => A1.sectionOf (Infinite.natEmbedding k (f i))
  have ha : Injective a := by
    intro i j h
    apply hf; apply (Infinite.natEmbedding k).injective; apply Sp.global.injective
    dsimp only [a] at h
    rw [← A1.sectionOf_coord, ← A1.sectionOf_coord, h]
  refine ⟨fun i => pair (d i) (a i), ?_,
    fun _ => pair_fst ..⟩
  intro i j h
  apply ha
  exact (pair_snd (d i) (a i)).symm.trans
    ((h =≫ _).trans (pair_snd (d j) (a j)))

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

open SFT

variable {k : Type} [Field k] (s : (Sp k).pt ℂ) (R : Type) [Ring R]

lemma bijective_pullB_affine (X : SchFT k) (i : ℤ) :
    Bijective (pullB s R i (singleMap (fst X (A1 k)))) := by
  have : ContractibleSpace ((A1 k).pt s) := (A1.anHomeomorph s).contractibleSpace
  rw [← (singleB s R i (X.prod (A1 k))).bijective.of_comp_iff',
    show singleB s R i _ ∘ pullB s R i (singleMap (fst X (A1 k))) =
      Betti.pullH R ((fst X (A1 k)).an s) i ∘ singleB s R i X
      from funext (fun x => singleB_pullB _ _ _ _ x)]
  exact (Betti.pullH_bijective_triv R _ (prodPtHomeo X (A1 k) s)
    (fun _ => rfl) i).comp (singleB s R i X).bijective

lemma bijective_pullB_markAffine {X : SchFT k} {I : Type} [Finite I]
    {d : I → (base (Sp k) ⟶ X)}
    {p : I → (base (Sp k) ⟶ X.prod (A1 k))} (w : ∀ u, p u ≫ fst X (A1 k) = d u)
    (i : ℤ) :
    Bijective (pullB s R i (markCellMap (fst X (A1 k)) id w)) := by
  refine qiso_pull_coneMap (Betti.via (anFunctor s) R) _ _ _ _ _ ?_
    (bijective_pullB_affine s R X) i
  intro j
  change Bijective (pullB s R j (singleMap (markReindex _ id)))
  rw [markReindex_id, singleMap_id, pullB, pullS_id]
  exact bijective_id

end OAI.NumberTheory.Transcendence.Cell
