module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Ambient
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Affine.Graph
import OAI.NumberTheory.Transcendence.Geo.Affine.Excision
import OAI.NumberTheory.Transcendence.Geo.Affine.ReplacePair
import OAI.NumberTheory.Transcendence.Geo.Affine.VertexLemmas
import OAI.NumberTheory.Transcendence.Geo.Betti.Triple
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import Mathlib.Analysis.Normed.Module.Connected

/-! # Graph reduction to ambient pairs
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open PairVertex Set SFT Betti

private lemma connected_complement {X W L : Type}
    [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace L] [ConnectedSpace X]
    (e : L ≃ₜ X × ℂ) (f : W → L) (a : ℂ) (h : ∀ w, (e (f w)).2 = a) :
    IsConnected (range f)ᶜ := by
  rw [← e.isConnected_image]
  let D := (univ : Set X) ×ˢ ({a}ᶜ : Set ℂ)
  have hd : Dense D := dense_univ.prod (dense_compl_singleton a)
  have hc : IsConnected D :=
    isConnected_univ.prod (isConnected_compl_singleton_of_one_lt_rank (by simp) a)
  apply hc.subset_closure _ (fun y _ => hd y)
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x, fun ⟨w, hw⟩ => hy.2 (hw ▸ h w), rfl⟩

private lemma triple_inj (F : Type) [Field F] (n : ℤ) {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace X] [ContractibleSpace Z]
    (b : C(Z, Y)) (i : C(Y, X)) :
    Function.Injective (δH F i rfl ∘ₗ πH F b n) := by
  have : Subsingleton (relCohom F (i.comp b) n) :=
    Cx.fiber.acyclic_iff.mpr (pull_qiso_contractible _) n
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨y,rfl⟩ := (exact_relPull_boundary F b i _ rfl rfl x).mp hx
  rw [Subsingleton.elim y 0, map_zero]

variable {K : Type} [Field K] {s : K →+* ℂ} {F : Type} [Field F]
    {st : Stabilization s F} {P : PairVertex K → Prop}

-- Padding ensures a connected complement.
private lemma embed
    (hp : Propagates st P) (ha : OnAmbient s P)
    {Z W X : SchFT K} (b : Z ⟶ W) (j : W ⟶ X)
    [IsClosedImmersion b.hom] [IsClosedImmersion j.hom]
    [Smooth X.π] [IsAffine X.X]
    [ContractibleSpace (Z.pt (Sp.pt s))] [ContractibleSpace (X.pt (Sp.pt s))]
    (n t : ℤ) : P (of b n t) := by
  let z := Sp.pt s
  let L := X.prod (A1 K)
  have aff : IsAffine L.X := prod_isAffine _ _
  have sm : Smooth L.π := by
    have : Smooth (fst X (A1 K)).hom :=
      MorphismProperty.of_isPullback (P := @Smooth) (prod_pb _ _).flip inferInstance
    rw [← (fst X (A1 K)).over]
    infer_instance
  let g := A1.sectionOf (0 : K)
  let i : W ⟶ L := pair j (W.toBase ≫ g)
  have : IsClosedImmersion i.hom := isClosedImmersion_pair_left _ _
  let e := (prodPtHomeo X (A1 K) z).trans
    ((Homeomorph.refl _).prodCongr (A1.anHomeomorph z))
  have : ContractibleSpace (L.pt z) := e.contractibleSpace
  refine hp.of_inj (.triple b i n t) (triple_inj F _ _ _)
    (ha _ sm aff ?_)
  apply connected_complement e _ (A1.anHomeomorph z (g.an z (basePt z)))
  intro w
  apply congrArg (A1.anHomeomorph z)
  change (snd X (A1 K)).an z (i.an z w) = _
  rw [← ContinuousMap.comp_apply, ← comp_an, pair_snd, comp_an,
    ContinuousMap.comp_apply, basePt_unique (W.toBase.an z w)]

private lemma affine_case [BettiExcision]
    (hp : Propagates st P) (ha : OnAmbient s P)
    {X Y : SchFT K} [IsAffine X.X] (i : Y ⟶ X)
    [IsClosedImmersion i.hom] (n t : ℤ) : P (of i n t) := by
  obtain ⟨l,m,_,_,W,b,j,a,c,_,_,_,pb,hc⟩ := exists_affine_graph i
  have := contractibleSpace_affSpace l (Sp.pt s)
  have := contractibleSpace_affSpace m (Sp.pt s)
  have exc : IsExcision b.hom a.hom :=
    Or.inl (.of_closed_cover _ _ fun w => (hc w).symm)
  exact hp.of_surj (.pull b i a c (isPullback_of_hom pb).w n t)
    ((BettiExcision.excision (Sp.pt s) F b a c i exc pb.flip).qiso n).2
    (embed hp ha b j n t)

theorem AmbientReduction.assemblyStep : BettiExcision → AmbientReduction := by
  intro _ K _ _ s F _ st P hp ha V
  obtain ⟨A,B,j,f,g,w,_,_,hi⟩ := exists_affine_replacement_pair V.i
  have := Geo.SASpace.metrizable univ (V.X.pt (Sp.pt s))
  exact hp.of_inj (.pull V.i j f g w V.n V.t) (hi (Sp.pt s) F _)
    (affine_case hp ha j V.n V.t)

end OAI.NumberTheory.Transcendence.TopAffine
