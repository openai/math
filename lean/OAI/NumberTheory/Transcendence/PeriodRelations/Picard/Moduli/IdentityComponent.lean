module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Gluing

/-!
# The neutral component

By translations, the space has open irreducible components.
It is separated (use subtraction).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

open Fam

variable {X : SchFT k} {T U V : Base k}

namespace ModuliSpace

variable (S : ModuliSpace X)

def zero : star k ⟶ S.P := S.classify.symm 0

@[simp] theorem classify_zero : S.classify S.zero = 0 := S.classify.apply_symm_apply _

@[simp] theorem points_zero : S.points S.zero = 0 := by rw [points_asPic,classify_zero,map_zero]

/-- Subtraction morphism in families. -/
def minus (f g : T ⟶ S.P) : T ⟶ S.P := S.classify.symm (S.classify f - S.classify g)

theorem classify_minus (f g : T ⟶ S.P) :
    S.classify (S.minus f g) = S.classify f - S.classify g := S.classify.apply_symm_apply _

theorem comp_minus (h : U ⟶ T) (f g : T ⟶ S.P) :
    h ≫ S.minus f g = S.minus (h ≫ f) (h ≫ g) := by
  apply S.classify.injective
  rw [classify_comp,classify_minus,classify_minus,classify_comp,classify_comp,map_sub]

theorem points_minus (t u : star k ⟶ S.P) :
    S.points (S.minus t u) = S.points t - S.points u := by
  simp only [points_asPic,classify_minus,map_sub]

theorem minus_zero (f g : T ⟶ S.P) (a : T ⟶ star k) :
    S.minus f g = a ≫ S.zero ↔ f = g := by
  rw [← S.classify.injective.eq_iff,classify_minus,classify_comp,classify_zero,map_zero,
    sub_eq_zero,S.classify.injective.eq_iff]

open MonoidalCategory CartesianMonoidalCategory

instance separated : IsSeparated S.P.hom := by
  let a := CartesianMonoidalCategory.fst S.P S.P
  let b := CartesianMonoidalCategory.snd S.P S.P
  have sq : IsPullback (toStar S.P) (lift (𝟙 S.P) (𝟙 S.P)) S.zero (S.minus a b) := by
    apply IsPullback.mk'
    · symm; rw [comp_minus,minus_zero,lift_fst,lift_snd]
    · intro T f g _ h
      have := congrArg (· ≫ a) h
      simpa [a] using this
    · intro T f g h
      have e := h.symm
      rw [comp_minus,minus_zero] at e
      refine ⟨g ≫ a,(toStar_uniq _).trans (toStar_uniq _).symm,
        CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
      · simp [a]
      · simpa only [Category.assoc,lift_snd,Category.comp_id] using e
  constructor
  exact MorphismProperty.of_isPullback (P:=@IsClosedImmersion) (sq.map (Over.forget _))
    (inferInstanceAs (IsClosedImmersion S.zero.left))

/-- Translate by b in Pic(X). -/
def plus (b : Pic X) : S.P ⟶ S.P :=
  S.minus (𝟙 S.P) (toStar _ ≫ S.points.symm (-b))

theorem points_plus (t : star k ⟶ S.P) (b) :
    S.points (t ≫ S.plus b) = S.points t + b := by
  have : t ≫ toStar _ = 𝟙 _ := (toStar_uniq _).trans (toStar_uniq _).symm
  rw [plus, comp_minus, Category.comp_id,← Category.assoc,this,
    Category.id_comp,points_minus,Equiv.apply_symm_apply,sub_neg_eq_add]

theorem plus_inv (b : Pic X) : S.plus b ≫ S.plus (-b) = 𝟙 _ := by
  rw [plus.eq_def S (-b),comp_minus,Category.comp_id,← Category.assoc,toStar_uniq (S.plus b ≫ _)]
  have e : S.classify (S.points.symm (- -b)) = - S.classify (S.points.symm (-b)) :=
    (asPic_bijective X).1 (by rw [map_neg (asPic X),← points_asPic,← points_asPic,
      Equiv.apply_symm_apply,Equiv.apply_symm_apply])
  apply S.classify.injective
  rw [plus, classify_minus,classify_minus,classify_comp,classify_comp,e,map_neg (pull _),
    sub_neg_eq_add,sub_add_cancel]

instance (b : Pic X) : IsIso (S.plus b) :=
  ⟨_,plus_inv S b, by simpa using plus_inv S (-b)⟩

theorem plus_move (t u : star k ⟶ S.P) :
    t ≫ S.plus (S.points u - S.points t) = u :=
  S.points.injective (by rw [points_plus,add_sub_cancel])

variable [IsAlgClosed k]

open TopologicalSpace

theorem irreducible_open (x : S.P.left) :
    ∃ W, IsOpen W ∧ IsPreirreducible W ∧ x ∈ W := by
  have := LocallyOfFiniteType.isLocallyNoetherian S.P.hom
  obtain ⟨n⟩ : Nonempty (Nbd S.P x) := inferInstance
  obtain ⟨y,_⟩ := n.mem
  have h := irreducibleComponent_mem_irreducibleComponents y
  obtain ⟨o,ho,ne,le⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ h
  have hi := h.1.2.open_subset ho le
  obtain ⟨t,ht⟩ := rational
    (n.j.left.isOpenEmbedding.isOpenMap _ ho).isLocallyClosed (ne.image _)
  obtain ⟨u,hu⟩ := rational (T:=S.P) isClosed_closure.isLocallyClosed
    ⟨x,subset_closure (Set.mem_singleton x)⟩
  let p := (S.plus (S.points u - S.points t)).left
  have wp : p (center t) = center u := congrArg center (S.plus_move t u)
  have : IsIso p := inferInstanceAs (IsIso ((Over.forget _).map (S.plus (S.points u - S.points t))))
  have Hop := p.isOpenEmbedding.isOpenMap _ (n.j.left.isOpenEmbedding.isOpenMap _ ho)
  refine ⟨_, Hop,(hi.image _ (by fun_prop)).image _ (by fun_prop), ?_⟩
  obtain ⟨_,h,rfl⟩ := mem_closure_iff.mp hu _ Hop ⟨_,ht,wp⟩
  exact h

theorem components (x : S.P.left) :
    IsOpen (connectedComponent x) ∧ IsIrreducible (connectedComponent x) := by
  obtain ⟨W,h,hi,hx⟩ := S.irreducible_open x
  have ho : IsOpen (closure W) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V,v,r,t⟩ := S.irreducible_open y
    refine ⟨V,fun z hz => mem_closure_iff.mpr (fun u hu hzu => ?_),v,t⟩
    obtain ⟨z,_,e⟩ := r u W hu h ⟨_,hz,hzu⟩ (mem_closure_iff.mp hy V v t)
    exact ⟨_,e⟩
  have hc : IsClopen (closure W) := ⟨isClosed_closure,ho⟩
  have eq : connectedComponent x = closure W :=
    (hc.connectedComponent_subset (subset_closure hx)).antisymm
      (hi.closure.isPreconnected.subset_connectedComponent (subset_closure hx))
  rw [eq]
  exact ⟨ho, ⟨_,subset_closure hx⟩,hi.closure⟩

theorem cc_surjective : Function.Surjective (cc (T := S.P)) := by
  intro c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨t,ht⟩ := rational (S.components x).1.isLocallyClosed
    ⟨_,mem_connectedComponent⟩
  exact ⟨t,ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq ht).symm⟩

/-- Open neutral component. -/
def neutral : S.P.left.Opens := ⟨_,(S.components (center S.zero)).1⟩

def part : Base k := sub S.neutral
def j : S.part ⟶ S.P := incl S.neutral

instance : IsOpenImmersion S.j.left := inferInstanceAs (IsOpenImmersion (incl S.neutral).left)

instance : LocallyOfFiniteType S.part.hom := by
  rw [← Over.w S.j]
  infer_instance

instance : IsSeparated S.part.hom := by
  rw [← Over.w S.j]
  infer_instance

instance : IrreducibleSpace S.part.left :=
  isIrreducible_iff_irreducibleSpace.mp (S.components _).2

/-- Component of a class is zero; as a test on actual maps. -/
def In (f : T ⟶ S.P) := Set.range f.left ⊆ S.neutral

theorem range_j : Set.range S.j.left = S.neutral := range_incl _

theorem in_iff (f : T ⟶ S.P) : S.In f ↔ ∃ g, g ≫ S.j = f := by
  rw [In, ← range_j]
  exact ⟨openLift _ _, fun ⟨_,e⟩ => range_le e⟩

theorem in_j : S.In S.j := S.range_j.le

theorem In.comp {S : ModuliSpace X} {f : T ⟶ S.P} (h : S.In f) (g : U ⟶ T) :
    S.In (g ≫ f) := (range_le rfl).trans h

theorem in_zero : S.In S.zero := by
  rw [In,range_center]
  exact Set.singleton_subset_iff.mpr mem_connectedComponent

theorem in_connected [ConnectedSpace T.left] (f : T ⟶ S.P) (t : star k ⟶ T)
    (h : S.In (t ≫ f)) : S.In f := by
  have e : center (t ≫ f) ∈ connectedComponent (center S.zero) := h ⟨_,rfl⟩
  change Set.range f.left ⊆ connectedComponent (center S.zero)
  rw [connectedComponent_eq e]
  exact (isPreconnected_range (by fun_prop : Continuous f.left)).subset_connectedComponent ⟨_,rfl⟩

theorem in_point_iff (t : star k ⟶ S.P) : S.In t ↔ cc S.zero = cc t := by
  rw [In, range_center,Set.singleton_subset_iff,cc,cc,ConnectedComponents.coe_eq_coe]
  change center t ∈ connectedComponent (center S.zero) ↔
    connectedComponent (center S.zero) = connectedComponent (center t)
  exact ⟨connectedComponent_eq, fun h => h.symm ▸ mem_connectedComponent⟩

end ModuliSpace

/-- Conversions from finite type category. -/
def baseHom {Y Z : SchFT k} : (Y ⟶ Z) ≃ (base Y.π ⟶ base Z.π) where
  toFun f := Over.homMk _ f.over
  invFun f := ⟨_, f.w⟩
  left_inv _ := rfl
  right_inv _ := rfl

def basePoint (Y : SchFT k) : (AGp.Duality.star k ⟶ Y) ≃ Point Y := baseHom

theorem atPt_slice {Y : SchFT k} (t : AGp.Duality.star k ⟶ Y) :
    atPt X (basePoint Y t) = (slice X t).hom := by
  apply pullback.hom_ext
  · exact (atPt_fst _).trans (congrArg SFT.Hom.hom (SFT.pair_fst (𝟙 X) (X.toBase ≫ t))).symm
  · exact (atPt_snd _).trans (congrArg SFT.Hom.hom (SFT.pair_snd (𝟙 X) (X.toBase ≫ t))).symm

theorem trivial_slice {Y : SchFT k} [ConnectedSpace Y.X]
    (L : (X.prod Y).X.Line) (t u : AGp.Duality.star k ⟶ Y) :
    cl X ((slice X t).hom.lineMap L) - cl X ((slice X u).hom.lineMap L) ∈ algTrivial X :=
  AddSubgroup.subset_closure ⟨Y, inferInstance, cl _ L,t,u,rfl⟩

namespace ModuliSpace

variable (S : ModuliSpace X)

/-- Component label of line class. -/
def label (a : Pic X) := cc (S.points.symm a)

theorem label_points (t : star k ⟶ S.P) : S.label (S.points t) = cc t := by
  rw [label,Equiv.symm_apply_apply]

theorem label_plus {a b : Pic X} (h : S.label a = S.label b) (c) :
    S.label (a + c) = S.label (b + c) := by
  obtain ⟨t,rfl⟩ := S.points.surjective a
  obtain ⟨u,rfl⟩ := S.points.surjective b
  rw [label_points,label_points] at h
  rw [← S.points_plus,← S.points_plus,label_points,label_points]
  exact congrArg (S.plus c).left.continuous.connectedComponentsMap h

def same : AddSubgroup (Pic X) where
  carrier := {a | S.label a = S.label 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    exact (S.label_plus ha b).trans (by rw [zero_add]; exact hb)
  neg_mem' := by
    intro a ha
    simpa using S.label_plus ha.symm (-a)

theorem label_eq {a b : Pic X} : S.label a = S.label b ↔ a - b ∈ S.same := by
  change _ ↔ S.label (a-b) = S.label 0
  exact ⟨fun h => by simpa [sub_eq_add_neg] using S.label_plus h (-b),
    fun h => by simpa using S.label_plus h b⟩

theorem fiber_points {Y : SchFT k} (g : base Y.π ⟶ S.P) {L : (X.prod Y).X.Line}
    (h : S.classify g = ofLine (X:=X) (T:=base Y.π) L) (t : AGp.Duality.star k ⟶ Y) :
    S.points (basePoint Y t ≫ g) = cl X ((slice X t).hom.lineMap L) := by
  erw [points_asPic,classify_comp,h,asPic_pull,atPt_slice]
  rfl

theorem algTrivial_le : algTrivial X ≤ S.same := by
  rw [algTrivial, AddSubgroup.closure_le]
  rintro _ ⟨Y,hY,F,t,u,rfl⟩
  obtain ⟨L,rfl⟩ := cl_surjective _ F
  obtain ⟨g,hg⟩ := S.classify.surjective (ofLine (T:=base Y.π) L)
  apply S.label_eq.mp
  rw [AGp.Duality.pull_cl, AGp.Duality.pull_cl,← S.fiber_points g hg,← S.fiber_points g hg,
    label_points,label_points]
  have w : cc (basePoint Y t) = cc (basePoint Y u) :=
    @Subsingleton.elim (ConnectedComponents Y.X) _ _ _
  exact congrArg g.left.continuous.connectedComponentsMap w

theorem same_iff [IsAlgClosed k] (t : star k ⟶ S.P) :
    S.points t ∈ S.same ↔ S.In t := by
  change S.label _ = S.label _ ↔ _
  rw [← S.points_zero, label_points,label_points,S.in_point_iff, eq_comm]

variable [IsAlgClosed k]

theorem in_of_points [LocallyOfFiniteType T.hom] (f : T ⟶ S.P)
    (h : ∀ t : star k ⟶ T, S.In (t ≫ f)) : S.In f := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨t,ht⟩ := rational (T:=T) isClosed_closure.isLocallyClosed
    ⟨x,subset_closure (Set.mem_singleton x)⟩
  obtain ⟨_,hh,rfl⟩ := mem_closure_iff.mp ht _ (f.left ⁻¹ᵁ S.neutral).isOpen (h t ⟨_,rfl⟩)
  exact hh

open MonoidalCategory CartesianMonoidalCategory

theorem in_minus (f g : T ⟶ S.P) (hf : S.In f) (hg : S.In g) :
    S.In (S.minus f g) := by
  obtain ⟨f,rfl⟩ := (S.in_iff f).mp hf
  obtain ⟨g,rfl⟩ := (S.in_iff g).mp hg
  let a := CartesianMonoidalCategory.fst S.part S.part
  let b := CartesianMonoidalCategory.snd S.part S.part
  have : LocallyOfFiniteType (S.part ⊗ S.part).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst S.part.hom S.part.hom ≫ S.part.hom))
  have hi : S.In (S.minus (a ≫ S.j) (b ≫ S.j)) := by
    apply in_of_points; intro t
    rw [comp_minus, ← same_iff, points_minus]
    exact S.same.sub_mem ((S.same_iff _).mpr ((S.in_j.comp a).comp t))
      ((S.same_iff _).mpr ((S.in_j.comp b).comp t))
  have := hi.comp (lift f g)
  rw [comp_minus, ← Category.assoc,← Category.assoc (lift f g),lift_fst,lift_snd] at this
  exact this

end ModuliSpace
end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
