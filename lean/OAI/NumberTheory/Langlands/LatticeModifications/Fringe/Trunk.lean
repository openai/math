module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Ratchet
public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.NumberTheory.Langlands.AG.Projective

/-!
# Perfect-QP and UC for finite sums
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] {X Y : Space k} {I : Type} [Finite I]
  {Z : I → Space k} {f : ∀ i, Z i ⟶ X}

/-- UC glues from a finite partition on source. -/
lemma partition_uc (h : OpenPartition f) {g : X ⟶ Y}
    (u : ∀ i, UniversallyClosed (f i ≫ g)) : UniversallyClosed g := by
  intro T W a b c sq S hs
  let j i := pb.snd (f i) a
  have p : OpenPartition j := h.base (fun i => pb.isPullback (f i) a)
  have : ptMap b '' S = ⋃ i, ptMap (j i ≫ b) '' (ptMap (j i) ⁻¹' S) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨i,t,rfl⟩ := p.cover x
      exact Set.mem_iUnion.mpr ⟨i,t,hx,ptMap_comp ..⟩
    · refine Set.iUnion_subset (fun i => ?_)
      rintro _ ⟨t,ht,rfl⟩
      exact ⟨_,ht,(ptMap_comp ..).symm⟩
  rw [this]
  exact isClosed_iUnion_of_finite (fun i =>
    ((u i).base ((pb.isPullback (f i) a).paste_vert sq)).isClosedMap _
      (hs.preimage (continuous_ptMap _)))

variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

private lemma tag [PerfectLocal p X] [Zariski X] [AmpleAPI] (h : OpenPartition f) :
    ∃ (Y : Space k) (g : X ⟶ Y), PerfectQP Y ∧
      ∀ i j x y, ptMap (f i ≫ g) x = ptMap (f j ≫ g) y → i = j := by
  let B (_ : I) := baseAlg k
  let V := Spec (OpenPartition.piAlg B)
  let a (i : I) : Spec (B i) ⟶ V := Spec.map (OpenPartition.eval B i)
  have ha : OpenPartition a := OpenPartition.specPi B
  -- As in AG.ChartBuild.Cover
  have aff : IsAffine V := .spec _
  have lft : LocallyFiniteType V.toPt := by
    apply Locally.of_local (representable _)
    intro x
    obtain ⟨i,hi⟩ := ha.cover x
    exact ⟨_, _, ha.openImm i, hi, BaseStable.of_iso LocallyFiniteType (ptIso k).inv⟩
  have hv : QP V :=
    QuasiProjMap.qp ⟨⟨lft,(aff.affine .pt _).quasiCompact⟩,_,
      (aff.ample (.one _)).relAmple QcSepScheme.separated⟩
  obtain ⟨g,hg⟩ := h.exists_desc (fun i => ((Z i).toPt ≫ (ptIso k).hom) ≫ a i)
  have := PerfectLocal.isPerfect (X := X) p
  refine ⟨_,perfection.homLift p g,hv.perfection p,fun i j x y e => ?_⟩
  have e' := congrArg (ptMap (perfection.proj p V)) e
  simp only [← ptMap_comp, Category.assoc, perfection.homLift_proj,hg] at e'
  simp only [ptMap_comp] at e'
  exact ha.uniq e'

variable [ChartedAPI k] [IsAlgClosed k]

include p in
omit [Finite I] in
private lemma pack (h : OpenPartition f) (q : ∀ i, PerfectQP (Z i)) (s : Finset I) :
    ∃ (Y : Space k) (g : X ⟶ Y), PerfectQP Y ∧
      ∀ i ∈ s, (Z i).Pt → ∃ r, f i ≫ g ≫ r = 𝟙 _ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨pt k,X.toPt,.pt p,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨Y,g,qy,rg⟩ := ih
    by_cases hn : Nonempty (Z i).Pt
    · obtain ⟨x,_⟩ := dotted (q i) isOpen_univ.isLocallyClosed ⟨hn.some,trivial⟩
      let a := (ptIso k).hom ≫ ofPoint x
      have := (q i).qcSepScheme
      let maps (j : I) : Z j ⟶ Z i :=
        if e : j = i then eqToHom (congrArg Z e) else (Z j).toPt ≫ a
      obtain ⟨b,hb⟩ := h.exists_desc maps
      refine ⟨_,prod.lift g b,qy.prod (q i),?_⟩
      intro j hj y
      rcases Finset.mem_insert.mp hj with rfl|hjs
      · exact ⟨prod.snd, show f _ ≫ b = 𝟙 _ by simp [hb,maps]⟩
      · obtain ⟨r,e⟩ := rg j hjs y
        exact ⟨prod.fst ≫ r,e⟩
    exact ⟨Y,g,qy,fun j hj y => rg j ((Finset.mem_insert.mp hj).resolve_left (by
      rintro rfl
      exact hn ⟨y⟩)) y⟩

lemma partition_pqp [AmpleAPI] [PerfectLocal p X] [Zariski X]
    (h : OpenPartition f) (q : ∀ i, PerfectQP (Z i)) (ux : UniversallyClosed X.toPt) :
    PerfectQP X := by
  let := Fintype.ofFinite I
  have scheme (i) := (q i).qcSepScheme
  obtain ⟨e,_⟩ := (disj.partition Z).iso h
  have := IsScheme.of_iso e
  obtain ⟨Y,g,qy,sep⟩ := tag p h
  obtain ⟨T,b,qt,rb⟩ := pack p h q Finset.univ
  have qq := qy.prod qt
  have := qq.qcSepScheme
  have := perf p qq
  apply closed_pqp p qq (f := prod.lift g b)
  refine PerfectLocal.closedImm_of_injective p (representable _) (.of_comp ux (QcSepScheme.sep _)) ?_
  intro K _ _ _ _
  let A := CommAlgCat.of k K
  have lift (x : X A) : ∃ i y, (f i).app y = x := by
    obtain ⟨i,e⟩ := h.cover (point x (IsLocalRing.closedPoint A))
    exact ⟨i,(h.openImm i).exists_lift_localRing x e⟩
  intro x y e
  obtain ⟨i,x,rfl⟩ := lift x
  obtain ⟨j,y,rfl⟩ := lift y
  have eg : (f i ≫ g).app x = (f j ≫ g).app y := congrArg Prod.fst e
  obtain rfl : i = j := sep i j (point x ⊥) (point y ⊥) (by rw [ptMap_point, ptMap_point, eg])
  obtain ⟨r,hr⟩ := rb i (Finset.mem_univ _) (point x ⊥)
  congr 1
  rw [← id_app x, ← id_app y, ← hr]
  exact congrArg r.app (congrArg Prod.snd e)

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
