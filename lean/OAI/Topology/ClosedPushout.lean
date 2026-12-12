import OAI.Topology.Bicollar.Parameter

/-!
Gluing along closed embeddings gives a quotient of a disjoint union. Both summands embed as closed
subspaces.
-/

/-! ## The quotient along closed embeddings -/

namespace OAI.Topology.ClosedPushout

open CollaredEnds Set Filter Function _root_.Topology TopologicalSpace

structure ClosedEmbedding (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] where
  map : C(X, Y)
  isClosedEmbedding_map : IsClosedEmbedding map
noncomputable section
variable {X Y Z U V A : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace A]

instance : FunLike (ClosedEmbedding X Y) X Y where
 coe f := f.map
 coe_injective:= fun f g h => by cases f; cases g; congr; exact DFunLike.coe_injective h

namespace ClosedEmbedding
variable (p : ClosedEmbedding X Y)

@[fun_prop] lemma isClosedEmbedding : IsClosedEmbedding p := p.isClosedEmbedding_map

@[fun_prop] lemma continuous : Continuous p := p.isClosedEmbedding.continuous

lemma isClosedMap : IsClosedMap p := p.isClosedEmbedding.isClosedMap

lemma injective : Injective p := p.isClosedEmbedding.injective

def ofMap (p : X→Y) (h : IsClosedEmbedding p) : ClosedEmbedding X Y := ⟨⟨p, h.continuous⟩, h⟩

def ofCollar [CompactSpace X] [T2Space Y] (f : Collar Y X) :=
  ClosedEmbedding.ofMap f.boundaryMap ⟨f.isEmbedding_boundaryMap, f.isClosed_boundary⟩

def ofHomeomorph (f : X≃ₜY) := ofMap f f.isClosedEmbedding

def prod (q : ClosedEmbedding U V) : ClosedEmbedding (X×U) (Y×V) :=
  ofMap (Prod.map p q) (p.isClosedEmbedding.prodMap q.isClosedEmbedding)

def id (X : Type) [TopologicalSpace X] := ofHomeomorph (Homeomorph.refl X)

end ClosedEmbedding

variable (p : ClosedEmbedding A X) (q : ClosedEmbedding A Y)
local notation "L" => Sum.inl
local notation "R" => Sum.inr

private def rel : X⊕Y → X⊕Y → Prop
 | .inl a, .inl b => a=b
 | .inr a, .inr b => a=b
 | .inl x, .inr y => ∃ a,p a=x ∧ q a=y
 | .inr y, .inl x => ∃ a,p a=x ∧ q a=y

def gluingSetoid : Setoid (X⊕Y) := ⟨rel p q, by
  constructor
  · rintro (x|x) <;> exact rfl
  · rintro (x|x) (y|y) h <;> first | exact (Eq.symm (by exact h)) | exact h
  rintro (x|x) (y|y) (z|z) h k <;> unfold rel at * <;> first | exact h.trans k | subst x; exact k | subst z; exact h | skip
  all_goals
    obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, v, w⟩ := k
    first | exact (congrArg p (q.injective w).symm).trans v | exact (congrArg q (p.injective v).symm).trans w⟩

def Space := Quotient (gluingSetoid p q)

instance : TopologicalSpace (Space p q) :=
  inferInstanceAs (TopologicalSpace (Quotient (gluingSetoid p q)))

def mk : X⊕Y→ Space p q := Quotient.mk _

def first (x : X) : Space p q := mk p q (L x)

def second (x : Y) : Space p q := mk p q (R x)

lemma mk_eq {x y} : mk p q x = mk p q y ↔ rel p q x y := Quotient.eq

lemma quotient_map : IsQuotientMap (mk p q) := @isQuotientMap_quotient_mk' _ _ _

lemma mem_range (x : Space p q) : x∈range (first p q) ∨ x∈range (second p q) := by
  obtain ⟨(y|y),rfl⟩ := (quotient_map p q).surjective x; exacts [Or.inl (mem_range_self y),Or.inr (mem_range_self y)]

lemma first_injective : Injective (first p q) := fun x y => (mk_eq p q (x:=L x) (y:=L y)).mp

lemma second_injective : Injective (second p q) := fun x y => (mk_eq p q (x := R x) (y := R y)).mp

lemma cross_eq {x y} : first p q x=second p q y ↔ ∃ a,p a=x∧ q a=y := mk_eq p q

lemma glue_eq (x) : first p q (p x)= second p q (q x) := (cross_eq p q).mpr ⟨x,rfl,rfl⟩

lemma is_closed {s : Set (Space p q)} : IsClosed s ↔ IsClosed (first p q ⁻¹' s) ∧ IsClosed (second p q ⁻¹' s) :=
  (quotient_map p q).isClosed_preimage.symm.trans isClosed_sum_iff

lemma is_open {s : Set (Space p q)} : IsOpen s ↔ IsOpen (first p q ⁻¹' s) ∧ IsOpen (second p q ⁻¹' s) :=
  (quotient_map p q).isOpen_preimage.symm.trans isOpen_sum_iff

@[fun_prop] lemma continuous_first : Continuous (first p q) := (quotient_map p q).continuous.comp continuous_inl

@[fun_prop] lemma continuous_second : Continuous (second p q) :=
  (quotient_map p q).continuous.comp continuous_inr

lemma preimage_first_image {s : Set X} : second p q ⁻¹' (first p q '' s)=q '' (p ⁻¹' s) := by
  ext x; constructor
  · rintro ⟨t, h, k⟩; obtain ⟨a, v, y⟩ := (cross_eq p q).mp k; exact ⟨a, (show p a ∈ s from v.symm ▸ h), y⟩
  rintro ⟨a, h, rfl⟩; exact ⟨p a, h, glue_eq p q a⟩

lemma preimage_second_image {s : Set Y} : first p q ⁻¹' (second p q '' s)=p '' (q ⁻¹' s) := by
  ext x; constructor
  · rintro ⟨t, h, k⟩; obtain ⟨a, v, y⟩ := (cross_eq p q).mp k.symm; exact ⟨a, (show q a ∈ s from y.symm ▸ h), v⟩
  rintro ⟨a, h, rfl⟩; exact ⟨q a, h, (glue_eq p q a).symm⟩

lemma isClosedEmbedding_first : IsClosedEmbedding (first p q) := .of_continuous_injective_isClosedMap (continuous_first ..) (first_injective p q) (by
  intro s h; rw [is_closed, preimage_image_eq _ (first_injective ..), preimage_first_image]; exact ⟨h, q.isClosedMap _ (h.preimage p.continuous)⟩)

lemma isClosedEmbedding_second : IsClosedEmbedding (second p q) :=
  .of_continuous_injective_isClosedMap (continuous_second ..) (second_injective p q) (by
  intro s h; rw [is_closed, preimage_image_eq _ (second_injective ..), preimage_second_image]; exact ⟨p.isClosedMap _ (h.preimage q.continuous), h⟩)

def inLeft := ClosedEmbedding.ofMap (first p q) (isClosedEmbedding_first p q)

def inRight := ClosedEmbedding.ofMap (second p q) (isClosedEmbedding_second p q)

instance [CompactSpace X] [CompactSpace Y] : CompactSpace (Space p q) := Quotient.compactSpace

instance [T2Space X] [T2Space Y] : T2Space (Space p q) := by
  apply t2_iff_isClosed_diagonal.mpr
  let L' := inLeft p q; let R' := inRight p q
  rw [show diagonal (Space p q) = (L'.prod L') '' diagonal X ∪ (R'.prod R') '' diagonal Y from ?e]
  exact ((L'.prod L').isClosedMap _ isClosed_diagonal).union
    ((R'.prod R').isClosedMap _ isClosed_diagonal)
  case e =>
    ext ⟨x, y⟩; constructor
    · rintro h; change x=y at h; subst y; obtain ⟨a,rfl⟩|⟨a,rfl⟩ := mem_range p q x;
      exacts [Or.inl ⟨(a, a), rfl, rfl⟩, Or.inr ⟨(a, a), rfl, rfl⟩]
    rintro (⟨e,k,h⟩|⟨e,k,h⟩) <;>  first | exact h ▸ congrArg L' k | exact h ▸ congrArg R' k

lemma continuous_iff {f : Space p q→Z} : Continuous f ↔ Continuous (f ∘ first p q) ∧ Continuous (f∘second p q) :=
  (quotient_map p q).continuous_iff.trans continuous_sum_dom

def lift (f : X→Z) (g : Y→Z) (h : f ∘ p = g ∘ q) : Space p q → Z :=
 Quotient.lift (s := gluingSetoid p q) (Sum.elim f g) fun a b k => by
   cases a <;> cases b <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> first
    | exact congrArg _ (show _=_ from k)
    | obtain ⟨x,rfl,rfl⟩:=k; first | exact congr_fun h x | exact (congr_fun h x).symm

def liftContinuous (f : C(X, Z)) (g : C(Y, Z)) (h : f∘p = g∘q) :=
  ContinuousMap.mk (lift p q f g h) ((continuous_iff p q).mpr
    ⟨f.continuous, g.continuous⟩)

end

end OAI.Topology.ClosedPushout

namespace OAI.Topology.ClosedPushout

open CollaredEnds Set Filter Function _root_.Topology TopologicalSpace
noncomputable section
variable {X Y Z Z' U V A B W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Z']
 [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace A] [TopologicalSpace B]
   [TopologicalSpace W]

lemma isClosed_of_cover_iff {p : ClosedEmbedding X Z} {q : ClosedEmbedding Y Z} {s : Set Z}
    (h : range p∪ range q = univ) :
    IsClosed s ↔ IsClosed (p ⁻¹' s) ∧ IsClosed (q ⁻¹' s) := by
  constructor
  · intro v; exact ⟨v.preimage p.continuous, v.preimage q.continuous⟩
  rintro ⟨a, b⟩; have w := (p.isClosedMap _ a).union (q.isClosedMap _ b)
  rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left, h, inter_univ] at w; exact w

lemma isOpen_of_cover_iff {p : ClosedEmbedding X Z} {q : ClosedEmbedding Y Z} {s : Set Z}
    (h : range p ∪ range q = univ) :
   IsOpen s ↔ IsOpen (p ⁻¹' s) ∧ IsOpen (q ⁻¹' s) := by simpa only [preimage_compl,isClosed_compl_iff] using isClosed_of_cover_iff (s:=sᶜ) h

variable (p : ClosedEmbedding A X) (q : ClosedEmbedding A Y)

def homeomorphOfCover (f : ClosedEmbedding X Z) (g : ClosedEmbedding Y Z)
    (h : range f∪ range g = univ)
    (e : ∀ x y, f x = g y ↔ ∃ a, p a = x ∧ q a = y) : Space p q ≃ₜ Z := by
  let F := liftContinuous p q f.map g.map (funext fun t => (e (p t) (q t)).mpr ⟨t, rfl, rfl⟩)
  have V (x) : F (first p q x)=f x := rfl; have U (y) : F (second p q y)=g y := rfl
  have B : Bijective F := by
    constructor
    · intro i j r
      obtain ⟨x,rfl⟩|⟨x,rfl⟩:=mem_range p q i <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩:= mem_range p q j <;> first
        | exact congrArg (first p q) (f.injective r)
        | exact (cross_eq p q).mpr ((e _ _).mp r)
        | exact ((cross_eq p q).mpr ((e _ _).mp r.symm)).symm
        | exact congrArg (second p q) (g.injective r)
    intro x; obtain ⟨x,r⟩|⟨x,r⟩:=h.ge (mem_univ x); exacts [⟨first p q x,r⟩,⟨second p q x,r⟩]
  exact Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective F B) F.continuous (by
   intro s t; apply (isOpen_of_cover_iff h).mpr; rw [is_open p q] at t
   let q1 := t.1; let q2:=t.2; change IsOpen ((F ∘ first p q) ⁻¹' (F '' s)) ∧ IsOpen ((F∘second p q) ⁻¹' (F '' s));
   simp only [preimage_comp, preimage_image_eq _ B.1]; exact ⟨q1, q2⟩)

variable (W)

def prodHomeomorph :
    Space (p.prod (ClosedEmbedding.id W)) (q.prod (ClosedEmbedding.id W)) ≃ₜ Space p q × W :=
 homeomorphOfCover _ _ ((inLeft p q).prod (ClosedEmbedding.id W))
   ((inRight p q).prod (ClosedEmbedding.id W))
   (eq_univ_of_forall (fun x=>by obtain ⟨p,h⟩|⟨p,h⟩:=mem_range p q x.1; exacts [Or.inl ⟨(p,x.2),Prod.ext h rfl⟩,Or.inr ⟨(p,x.2),Prod.ext h rfl⟩]))
   (fun x y => by
     constructor; rotate_left
     · rintro ⟨⟨x, v⟩, rfl, rfl⟩; exact Prod.ext (glue_eq p q x) rfl
     intro t; obtain ⟨a, v, u⟩ := (cross_eq p q).mp (show _ from congrArg Prod.fst t); exact ⟨(a, x.2), Prod.ext v rfl,
        Prod.ext u (congrArg (fun t : Space p q × W => t.2) t)⟩)

end

end OAI.Topology.ClosedPushout

/-! ## Attaching a collar -/

namespace OAI.Topology.ClosedPushout

open CollaredEnds Bicollar.Parameter Set Filter Function _root_.Topology TopologicalSpace
noncomputable section
variable {X Y Z U A : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
    [TopologicalSpace U] [TopologicalSpace Z]

variable (A)

def atZero : ClosedEmbedding A (A×CollarInterval) :=
  ClosedEmbedding.ofMap (fun x => (x, origin)) ⟨isEmbedding_prodMkLeft origin,
      (by rw [show range (fun x : A => (x, origin)) = Prod.snd ⁻¹' {origin} from ?_]; exact isClosed_singleton.preimage continuous_snd; ext ⟨x, y⟩; simp [eq_comm (b := y)])⟩

end

end OAI.Topology.ClosedPushout
