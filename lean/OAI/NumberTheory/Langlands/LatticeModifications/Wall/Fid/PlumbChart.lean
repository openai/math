module

public import OAI.NumberTheory.Langlands.AG.ChartedLocalDegree
import OAI.NumberTheory.Langlands.AG.ECy.Top
import OAI.NumberTheory.Langlands.AG.Smooth

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Set

variable {k : Type} [Field k] [ChartDimAPI k] {X U : Space k} {u : U ⟶ X} {d : ℤ}

/-- A chart hitting a specialization of a top point also lifts the top point. -/
private lemma top_lift (hx : Charted X) (hd : DimLE X d) (hu : PQPChart u)
    (y : U.Pt) (x : X.Pt) (ht : HasDim x d) (hs : ptMap u y ∈ closure {x}) :
    ∃ p, HasDim p d ∧ ptMap u p = x ∧ y ∈ closure {p} := by
  have ho := hu.etale.smooth.flat.isOpenMap hu.etale.smooth.locallyFinitePresentation
  have ht' (p : U.Pt) (hp : ptMap u p = x) : HasDim p d := (hu.hasDim hx p).mp (hp.symm ▸ ht)
  have hfin : (ptMap u ⁻¹' {x}).Finite :=
    (hu.charted.finite_hasDim (hu.dimLE hx hd)).subset fun p hp => ht' p hp
  have : y ∈ closure (ptMap u ⁻¹' {x}) :=
    ho.preimage_closure_subset_closure_preimage hs
  rw [← Set.biUnion_of_singleton (ptMap u ⁻¹' {x}),hfin.closure_biUnion] at this
  obtain ⟨p,hp,hy⟩ := mem_iUnion₂.mp this
  exact ⟨p, ht' p hp, hp, hy⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)] [ChartChow k]
  [ECyAPI k] [AffPosAPI k]

public lemma positive_test (hx : Charted X) (hd : DimLE X d) (hu : PQPChart u)
    {ι : Type} [Finite ι] (hn : ↑(Nat.card ι) = d)
    {f : U ⟶ AffSpace (pt k) ι} {x : pt k ⟶ U} (hi : IsolatedAt f x)
    {z : ECy X d} (hz : z.Effective) :
    0 ≤ localDegree f x (ECy.eval u z) (fundamental _) ∧
      (0 < localDegree f x (ECy.eval u z) (fundamental _) ↔
        ∃ p, HasDim p d ∧ ptMap u (bpt x) ∈ closure {p} ∧ ECy.coeff p z ≠ 0) := by
  have hp := AffPosAPI.degree hu.domain hn (hu.dimLE hx hd) hi
    (hz.pull hx hu.charted hu.etale hd)
  have hui : PQPChart (𝟙 U) := ⟨hu.domain,ChartedAPI.etale_isIso _⟩
  rw [ECy.eval_pull hu.etale hui,Category.id_comp] at hp
  refine ⟨hp.1, hp.2.trans ?_⟩
  constructor
  · rintro ⟨p,ht,h,ne⟩
    obtain ⟨_,_,e⟩ := ECy.coeff_pull hx hu.charted hu.etale hd p ht
    refine ⟨ptMap u p,(hu.hasDim hx p).mpr ht,?_,fun hh => ne (by rw [e,hh,mul_zero])⟩
    exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h).map (continuous_ptMap u))
  · rintro ⟨p,ht,h,ne⟩
    obtain ⟨q,ht',rfl,hq⟩ := top_lift hx hd hu _ _ ht h
    obtain ⟨_,hr,e⟩ := ECy.coeff_pull hx hu.charted hu.etale hd q ht'
    exact ⟨q,ht',hq,(e z).symm ▸ mul_ne_zero hr.ne' ne⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
