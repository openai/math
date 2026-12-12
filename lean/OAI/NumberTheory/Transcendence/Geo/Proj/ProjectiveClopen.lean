module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple

/-!
# Projectivity on clopen pieces

Both projectivity and quasi-projectivity can be glued in the source across
a finite clopen cover (over an arbitrary base).

Extend the projective embeddings on the pieces to global maps. Add markers
so that we remember the pieces. Taking the product of the resulting maps
gives an immersion into a scheme projective over the base. In the projective
case the image of each piece in the target is closed, hence so is the whole.
-/

public section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}}

theorem Scheme.exists_glue_disjoint {ι : Type*} (U : ι → X.Opens)
    (cover : ∀ x : X, ∃ i, x ∈ U i) (disj : ∀ x i j, x ∈ U i → x ∈ U j → i = j)
    (a : ∀ i, (U i : Scheme) ⟶ Y) :
    ∃ g : X ⟶ Y, ∀ i, (U i).ι ≫ g = a i := by
  let 𝒰 := X.openCoverOfIsOpenCover U (top_unique fun x _ =>
    TopologicalSpace.Opens.mem_iSup.mpr (cover x))
  have e (i j) :
      pullback.fst (U i).ι (U j).ι ≫ a i = pullback.snd (U i).ι (U j).ι ≫ a j := by
    by_cases h : i = j
    · subst j
      rw [(cancel_mono (U i).ι).mp pullback.condition]
    have : IsEmpty ↥(pullback (U i).ι (U j).ι) := isEmpty_of_commSq ⟨pullback.condition⟩ (by
      rw [(U i).range_ι, (U j).range_ι]
      exact Set.disjoint_left.mpr fun _ hi hj => h (disj _ i j hi hj))
    exact isInitialOfIsEmpty.hom_ext _ _
  exact ⟨_, fun i => 𝒰.ι_glueMorphisms a e i⟩

/-- A map out of a clopen piece extends if we already have *some*
map on the whole source. -/
theorem Scheme.exists_extension_clopen {V : X.Opens} (hc : IsClosed (V : Set X))
    (a : (V : Scheme) ⟶ Y) (b : X ⟶ Y) : ∃ g, V.ι ≫ g = a := by
  classical
  let W : X.Opens := ⟨_, hc.isOpen_compl⟩
  let U : Bool → X.Opens := Bool.rec V W
  have cov (x : X) : ∃ i, x ∈ U i :=
    if h : x ∈ V then ⟨false,h⟩ else ⟨true,h⟩
  have disj (x : X) (i j) (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
    cases i <;> cases j
    · rfl
    · exact (hj hi).elim
    · exact (hi hj).elim
    · rfl
  obtain ⟨g, hg⟩ := exists_glue_disjoint U cov disj (Bool.rec a (W.ι ≫ b))
  exact ⟨g, hg false⟩

open OAI.NumberTheory.Transcendence

private theorem marker {V : X.Opens} (hc : IsClosed (V : Set X)) :
    ∃ b : X ⟶ PSpace Bool, b ⁻¹ᵁ PSpace.chart true = V := by
  classical
  let s : X.Raw := fun x => if x ∈ V then 1 else 0
  have hs : (1 : X.Line).Reg s := by
    intro x
    by_cases hx : x ∈ V
    · exact (LineBundle.regAt_one _ x).congr
        (Filter.mem_of_superset (V.isOpen.mem_nhds hx) fun _ hy => (ite_eq_left hy).symm)
    · exact (LineBundle.regAt_zero _ x).congr
        (Filter.mem_of_superset (hc.isOpen_compl.mem_nhds hx) fun _ hy => (ite_eq_right hy).symm)
  have hg : (1 : X.Line).Generates (Bool.rec (1 : X.Raw) s) :=
    ⟨Bool.rec (LineBundle.reg_one _) hs, fun _ => ⟨false, isUnit_one⟩⟩
  refine ⟨hg.hom, (hg.preimage_chart true).trans ?_⟩
  ext x
  change x ∈ X.unitOpen s ↔ _
  rw [hs.mem_unitOpen]
  by_cases hx : x ∈ V <;> simp [s, hx]

/-!
## Partial witnesses

A map over S into a projective S-scheme witnesses a set of pieces, if
each piece is the preimage of an open in the target and is immersed.
-/

private def Sees (g : X ⟶ Y) (V : X.Opens) : Prop :=
  (∃ W, g ⁻¹ᵁ W = V) ∧ IsImmersion (V.ι ≫ g)

private theorem Sees.factor {V : X.Opens} {g : X ⟶ Y} (h : Sees g V)
    {p : X ⟶ S} {q : S ⟶ Y} (e : p ≫ q = g) : Sees p V := by
  subst g
  obtain ⟨⟨W, hw⟩, hi⟩ := h
  rw [← Category.assoc] at hi
  exact ⟨⟨q ⁻¹ᵁ W, hw⟩, .of_comp _ q⟩

private theorem Sees.local_immersion {V : X.Opens} {g : X ⟶ Y} (h : Sees g V)
    {x : X} (hx : x ∈ V) : ∃ W : Y.Opens, g x ∈ W ∧ IsImmersion (g ∣_ W) := by
  obtain ⟨⟨W, rfl⟩, hi⟩ := h
  rw [← (isPullback_morphismRestrict g W).w] at hi
  exact ⟨W, hx, .of_comp _ W.ι⟩

private def Witness (f : X ⟶ S) (T : Set X.Opens) : Prop :=
  ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
    p ≫ q = f ∧ IsProjective q ∧ ∀ V ∈ T, Sees p V

private theorem Witness.union {f : X ⟶ S} {T T' : Set X.Opens}
    (h : Witness f T) (h' : Witness f T') : Witness f (T ∪ T') := by
  obtain ⟨_, p, q, hp, _, hs⟩ := h
  obtain ⟨_, p', q', hp', _, hs'⟩ := h'
  refine ⟨_, pullback.lift p p' (hp.trans hp'.symm), pullback.fst q q' ≫ q,
    by rw [pullback.lift_fst_assoc, hp], inferInstance, ?_⟩
  rintro V (h | h)
  · exact (hs V h).factor (pullback.lift_fst ..)
  · exact (hs' V h).factor (pullback.lift_snd ..)

private theorem witness_piece (f : X ⟶ S) {V : X.Opens} (hc : IsClosed (V : Set X))
    (h : IsQuasiProjective (V.ι ≫ f)) : Witness f {V} := by
  rcases isEmpty_or_nonempty V.toScheme with hV | ⟨⟨x⟩⟩
  · refine ⟨_, f, 𝟙 _, Category.comp_id _, inferInstance, ?_⟩
    rintro _ rfl
    exact ⟨⟨⊥, le_antisymm (fun _ hx => hx.elim)
      (fun x hx => (hV.false ⟨x,hx⟩).elim)⟩, inferInstance⟩
  obtain ⟨ι, _, g, hg⟩ := h.embedding
  obtain ⟨i, _⟩ := PSpace.exists_mem_chart (g x)
  obtain ⟨g₀, _⟩ := PSpace.exists_hom_chart (T := X) i (fun _ => 0)
  obtain ⟨a, ha⟩ := Scheme.exists_extension_clopen hc g g₀
  obtain ⟨b, hb⟩ := marker hc
  let p := prod.lift (prod.lift f a) b
  refine ⟨_, p, prod.fst ≫ prod.fst, by simp [p],
    inferInstance, ?_⟩
  have hi : IsImmersion ((V.ι ≫ p) ≫ prod.fst) := by
    unfold p
    rwa [Category.assoc, prod.lift_fst, prod.comp_lift, ha]
  have hp : p ⁻¹ᵁ ((prod.snd : (S ⨯ PSpace ι) ⨯ PSpace Bool ⟶ _) ⁻¹ᵁ PSpace.chart true) = V := by
    unfold p
    rw [← Scheme.Hom.comp_preimage, prod.lift_snd, hb]
  exact fun _ hm => (Set.mem_singleton_iff.mp hm).symm ▸
    (show Sees p V from ⟨⟨_, hp⟩, .of_comp _ prod.fst⟩)

private theorem clopen_embedding (f : X ⟶ S) {T : Set X.Opens} (ht : T.Finite)
    (cov : ∀ x : X, ∃ V ∈ T, x ∈ V)
    (h : ∀ V ∈ T, IsClosed (V : Set X) ∧ IsQuasiProjective (V.ι ≫ f)) :
    ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
      p ≫ q = f ∧ IsProjective q ∧ IsImmersion p := by
  have hw : Witness f T := by
    clear cov
    induction T, ht using Set.Finite.induction_on with
    | empty => exact ⟨_, f, 𝟙 _, Category.comp_id _, inferInstance, fun _ hx => hx.elim⟩
    | @insert V T _ _ ih =>
      obtain ⟨hc,hV⟩ := h V (.inl rfl)
      exact (witness_piece f hc hV).union (ih fun _ hx => h _ (.inr hx))
  obtain ⟨_, p, q, e, hq, hs⟩ := hw
  exact ⟨_, p, q, e, hq, IsImmersion.of_forall_exists_mem p fun x =>
    let ⟨V,hV,hx⟩ := cov x
    (hs V hV).local_immersion hx⟩

/-! ## Finite clopen gluing -/

variable {ι : Type*} [Finite ι] (f : X ⟶ S) (U : ι → X.Opens)

theorem QuasiCompact.of_finite_cover {Z : ι → Scheme} (p : ∀ i, Z i ⟶ X)
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i))
    (h : ∀ i, QuasiCompact (p i ≫ f)) : QuasiCompact f := by
  constructor
  intro V ho hc
  have e : f ⁻¹' V = ⋃ i, p i '' ((p i ≫ f) ⁻¹' V) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,y,rfl⟩ := cov x
      exact Set.mem_iUnion.mpr ⟨i, y, hx, rfl⟩
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
      exact hy
  rw [e]
  exact isCompact_iUnion fun i => ((h i).isCompact_preimage V ho hc).image (p i).continuous

private theorem clopen_embedding_family (hc : ∀ i, IsClosed (U i : Set X))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsQuasiProjective ((U i).ι ≫ f)) :
    ∃ (Z : Scheme) (p : X ⟶ Z) (q : Z ⟶ S),
      p ≫ q = f ∧ IsProjective q ∧ IsImmersion p := by
  refine clopen_embedding f (Set.finite_range U)
    (fun x => let ⟨i,hx⟩ := cov x; ⟨_, ⟨i,rfl⟩, hx⟩) ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨hc i, h i⟩

theorem IsQuasiProjective.of_clopen (hc : ∀ i, IsClosed (U i : Set X))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsQuasiProjective ((U i).ι ≫ f)) : IsQuasiProjective f := by
  obtain ⟨_, p, q, rfl, _, _⟩ := clopen_embedding_family f U hc cov h
  have : QuasiCompact (p ≫ q) := .of_finite_cover _ (fun i => (U i).ι)
    (fun x => let ⟨i,hx⟩ := cov x; ⟨i,⟨x,hx⟩,rfl⟩)
    (fun i => (h i).quasiCompact)
  have := IsProjective.isProper q
  have := IsProjective.isQuasiProjective q
  have := QuasiCompact.of_comp p q
  have := of_isImmersion p
  infer_instance

theorem IsProjective.of_clopen (hc : ∀ i, IsClosed (U i : Set X))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (h : ∀ i, IsProjective ((U i).ι ≫ f)) : IsProjective f := by
  obtain ⟨_, p, q, rfl, _, _⟩ := clopen_embedding_family f U hc cov
    (fun i => have := h i; isQuasiProjective _)
  have := isProper q
  have : IsClosed (Set.range p) := by
    have e : Set.range p = ⋃ i, Set.range ((U i).ι ≫ p) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x,rfl⟩
        obtain ⟨i,hx⟩ := cov x
        exact Set.mem_iUnion.mpr ⟨i,⟨x,hx⟩,rfl⟩
      · exact Set.iUnion_subset fun _ _ ⟨x,hx⟩ => ⟨x.val,hx⟩
    rw [e]
    refine isClosed_iUnion_of_finite fun i => ?_
    have := h i
    have : IsProper (((U i).ι ≫ p) ≫ q) := by rw [Category.assoc]; exact isProper _
    have := IsProper.of_comp ((U i).ι ≫ p) q
    exact ((U i).ι ≫ p).isClosedMap.isClosed_range
  have := IsClosedImmersion.of_isPreimmersion p this
  have := of_isClosedImmersion p
  infer_instance

variable {Z : ι → Scheme.{0}} (p : ∀ i, Z i ⟶ X)
  [∀ i, IsOpenImmersion (p i)] [∀ i, IsClosedImmersion (p i)]

theorem IsQuasiProjective.iff_clopen_cover
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    IsQuasiProjective f ↔ ∀ i, IsQuasiProjective (p i ≫ f) := by
  constructor
  · intro h i
    have := of_isImmersion (p i)
    infer_instance
  · intro h
    refine of_clopen f (fun i => (p i).opensRange)
      (fun i => (p i).isClosedMap.isClosed_range) cov (fun i => ?_)
    have := h i
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    infer_instance

theorem IsProjective.iff_clopen_cover
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    IsProjective f ↔ ∀ i, IsProjective (p i ≫ f) := by
  constructor
  · intro h i
    have := of_isClosedImmersion (p i)
    infer_instance
  · intro h
    refine of_clopen f (fun i => (p i).opensRange)
      (fun i => (p i).isClosedMap.isClosed_range) cov (fun i => ?_)
    have := h i
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    infer_instance

end AlgebraicGeometry
