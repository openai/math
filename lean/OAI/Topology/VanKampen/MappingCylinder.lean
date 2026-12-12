import OAI.Topology.ClosedPushout
import OAI.Topology.Subspaces.OpenUnitInterval

/-!
The mapping cylinder of a closed embedding retracts onto the target by contracting each interval
fiber.
-/

namespace OAI.Topology.VanKampen.MappingCylinder

open Set Function _root_.Topology TopologicalSpace CollaredEnds ClosedPushout
open scoped VanKampen unitInterval Function
noncomputable section
variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y]
 [T2Space X]

variable (p : ClosedEmbedding A X)

abbrev Space := ClosedPushout.Space p (atZero A)

abbrev inclusion := inLeft p (atZero A)

abbrev cylinderMap := inRight p (atZero A)

omit [T2Space X] in
lemma glue_eq (x : A) : MappingCylinder.inclusion p (p x) = cylinderMap p (x, origin) :=
  ClosedPushout.glue_eq ..

private def contract (r : CollarInterval) (t : I) : CollarInterval := ⟨(1-t.val)*r.val, by
 have e : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2; constructor
 · exact mul_nonneg e r.property.1
 nlinarith [r.property.2, r.property.1, t.property.1]⟩

private lemma contract_zero (r) : contract r 0 = r := Subtype.ext (by simp [contract])

private lemma contract_one (r) : contract r 1 = origin := Subtype.ext (by simp [contract])

private lemma contract_fixed (p) : contract origin p = origin := Subtype.ext (by simp [contract])

private def baseHomotopy := (MappingCylinder.inclusion p).map.comp (ContinuousMap.fst : C(X×I, X))

private def cylinderHomotopy : C((A×CollarInterval) × I, MappingCylinder.Space p) :=
  ⟨fun x => cylinderMap p (x.1.1, contract x.1.2 x.2), by unfold contract; fun_prop⟩

omit [T2Space X] in
private lemma homotopies_agree :
    baseHomotopy p∘(p.prod (ClosedEmbedding.id I)) = cylinderHomotopy p∘
      ((atZero A).prod (ClosedEmbedding.id I)) := by
 funext x; change MappingCylinder.inclusion p _ = cylinderMap p (x.1, contract origin x.2); rw [contract_fixed]; exact MappingCylinder.glue_eq ..

private def deformation :=
  (liftContinuous _ _ _ _ (homotopies_agree p)).comp (asContinuousMap
      (prodHomeomorph I p (atZero A)).symm)

omit [T2Space X] in
lemma deformation_inclusion (x : X) (t : I) :
    deformation p (MappingCylinder.inclusion p x, t) = MappingCylinder.inclusion p x := by
  change liftContinuous _ _ _ _ (homotopies_agree p) ((prodHomeomorph I p (atZero A)).symm ((prodHomeomorph I p (atZero A)) (first _ _ (x,t)))) = _
  rw [Homeomorph.symm_apply_apply]; rfl

omit [T2Space X] in
lemma deformation_cylinderMap (x : A×CollarInterval) (t : I) :
    deformation p (cylinderMap p x, t) = cylinderMap p (x.1, contract x.2 t) := by
  change liftContinuous _ _ _ _ (homotopies_agree p) ((prodHomeomorph I p (atZero A)).symm
      ((prodHomeomorph I p (atZero A)) (second _ _ (x, t)))) = _
  rw [Homeomorph.symm_apply_apply]; rfl

omit [T2Space X] in
lemma deformation_zero (x : MappingCylinder.Space p) : deformation p (x, 0) = x := by
  obtain ⟨x,rfl⟩|⟨x,rfl⟩:= mem_range p (atZero A) x; exact deformation_inclusion ..
  erw [deformation_cylinderMap p, contract_zero]; rfl

omit [T2Space X] in
lemma deformation_one (x) : deformation p (x, 1) ∈ range (MappingCylinder.inclusion p) := by
  obtain ⟨x,rfl⟩|⟨x,rfl⟩:= mem_range p (atZero A) x
  · exact ⟨x, (deformation_inclusion ..).symm⟩
  erw [deformation_cylinderMap p, contract_one]; exact ⟨p x.1, MappingCylinder.glue_eq p _⟩

instance pathConnected [PathConnectedSpace X] : PathConnectedSpace (MappingCylinder.Space p) := by
  have d (x : MappingCylinder.Space p) : Joined x (deformation p (x, 1)) := ⟨{ toFun t := deformation p (x, t), source' := deformation_zero p x, target' := rfl, continuous_toFun := by fun_prop }⟩
  refine ⟨⟨MappingCylinder.inclusion p (Classical.arbitrary X)⟩, fun x y => ((d x).trans ?_).trans
      (d y).symm⟩
  obtain ⟨u, w⟩ := deformation_one p x; obtain ⟨v, q⟩ := deformation_one p y; rw [← w, ← q]; exact (PathConnectedSpace.joined u v).map (MappingCylinder.inclusion p).continuous

omit [T2Space X] in
lemma deformsCompactMaps : DeformsCompactMaps (range (MappingCylinder.inclusion p)) :=
  .of_deformation_retract ((deformation p).comp (asContinuousMap (Homeomorph.prodComm ..)))
    (deformation_zero p)
  (deformation_one p) (by rintro x ⟨u, rfl⟩; exact deformation_inclusion p u)

variable {p}

variable (p)

variable (f : Collar X A) (g : Collar Y A) [T2Space Y] [CompactSpace A] [T2Space A]

abbrev CollarExtension := MappingCylinder.Space (ClosedEmbedding.ofCollar f)

abbrev DoubleCollar (A : Type) [TopologicalSpace A] := MappingCylinder.Space (atZero A)

instance contractible_interval : ContractibleSpace CollarInterval :=
  (convex_Ico (0 : ℝ) 1).contractibleSpace ⟨_, origin.property⟩

instance pathConnected_doubleCollar [PathConnectedSpace A] : PathConnectedSpace (DoubleCollar A) :=
  inferInstanceAs (PathConnectedSpace (MappingCylinder.Space (atZero A)))

end

end OAI.Topology.VanKampen.MappingCylinder

/-! Glue into disjoint pieces. -/

namespace OAI.Topology.VanKampen

open Set Function _root_.Topology TopologicalSpace Filter CollaredEnds ClosedPushout
  Bicollar.Parameter MappingCylinder
open scoped VanKampen unitInterval Function
noncomputable section
variable {X Y Z B ι κ : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace Z] {D : ι→Type} {E : ι→κ→Type} [∀ i, TopologicalSpace (D i)]
      [∀ i j, TopologicalSpace (E i j)]

lemma mem_clopen_of_preconnected (s : Set Y) (h : IsClopen s) (b : X→Y) (p : Continuous b)
    [PreconnectedSpace X] (x y : X) (v : b x ∈ s) :
    b y ∈ s := by
   change y ∈ b⁻¹' _; rw [(h.preimage p).eq_univ ⟨x, v⟩]; trivial

namespace CylinderComponents

variable (q : Collar Y B) [CompactSpace B] [T2Space Y] [T2Space B]

def retraction :=
  liftContinuous (ClosedEmbedding.ofCollar q) (atZero B) (.id Y)
    ((ClosedEmbedding.ofCollar q).map.comp .fst) rfl

abbrev inclusion := MappingCylinder.inclusion (ClosedEmbedding.ofCollar q)

variable (f : OpenPatch X Y)

def component : Set (CollarExtension q) := retraction q ⁻¹' f.image

omit [T2Space B] in
lemma isOpen_component : IsOpen (component q f) := f.isOpen_image.preimage (retraction q).continuous

omit [T2Space B] in
lemma isClopen_component (v : IsClosed f.image) : IsClopen (component q f) :=
  ⟨v.preimage (retraction q).continuous, isOpen_component q f⟩

omit [T2Space B] in
lemma inclusion_mem_component {x : Y} :
    CylinderComponents.inclusion q x ∈ component q f ↔ x ∈ f.image := Iff.rfl

def componentInclusion : C(X, component q f) :=
  ⟨fun x => ⟨CylinderComponents.inclusion q (f x), inclusion_mem_component _ _|>.mpr
        (f.mem_image _)⟩, by fun_prop⟩

omit [T2Space B] in
lemma mem_range_componentInclusion (z : component q f) :
    z ∈ range (componentInclusion q f) ↔ z.val ∈ range (CylinderComponents.inclusion q) := by
 constructor; rintro ⟨x, rfl⟩; exact mem_range_self _
 rintro ⟨x, h⟩; obtain ⟨x, rfl⟩ := (inclusion_mem_component q f).mp (h ▸ z.property); exact ⟨x, Subtype.ext h⟩

omit [T2Space B] in
lemma deformsCompactMaps_component (v : IsClosed f.image) :
    DeformsCompactMaps (range (componentInclusion q f)) where
 exists_deformation g := by
   obtain ⟨G, x, y, t⟩ :=
     (MappingCylinder.deformsCompactMaps (ClosedEmbedding.ofCollar q)).exists_deformation
       ((VanKampen.inclusion (component q f)).comp g)
   have u (x' : I × _) : G x' ∈ component q f :=
     mem_clopen_of_preconnected _ (isClopen_component q f v) (sliceRight G x'.2)
       (sliceRight G x'.2).continuous 0 x'.1
     (show G (0, x'.2) ∈ _ from (x x'.2) ▸ (g x'.2).property)
   let F := ContinuousMap.mk (fun x' => (⟨_, u x'⟩ : component q f)) (by fun_prop)
   exact ⟨F, fun y => Subtype.ext (x y), fun z => (mem_range_componentInclusion q f (F (1, z))).mpr
       (y z), fun z h s => Subtype.ext (t _ ((mem_range_componentInclusion q f _).mp h) _)⟩

omit [T2Space B] in
lemma pathConnected_component (v : IsClosed f.image) [PathConnectedSpace X] :
    PathConnectedSpace (component q f) := by
 let V := component q f; let p : X→V := componentInclusion q f
 have t (x : V) : ∃ u, Joined x (p u) := by
   obtain ⟨G, a, b, -⟩ :=
     (deformsCompactMaps_component q f v).exists_deformation (ContinuousMap.const Unit x)
   obtain ⟨t, h⟩ := b (); exact ⟨t, ⟨{ toFun s := G (s, ()), continuous_toFun := by fun_prop, source' := a (), target' := h.symm }⟩⟩
 refine ⟨⟨p (Classical.arbitrary X)⟩, fun x y => ((t x).choose_spec).trans
     (?H : Joined (p ((t x).choose)) y)⟩
 case H => exact Joined.trans ((PathConnectedSpace.joined ((t x).choose) ((t y).choose)).map (componentInclusion q f).continuous) ((t y).choose_spec).symm

end CylinderComponents

structure CollarCover (p : Collar X B) (q : Collar Y B) (D : ι→Type) (E : ι→κ→Type)
    [∀i, TopologicalSpace (D i)] [∀i j, TopologicalSpace (E i j)] where
   component (i) : OpenPatch (D i) Y
   disjoint_components : Pairwise (Disjoint on (fun i => (component i).image))
   cover_components (x : Y) : ∃ i, x ∈ (component i).image
   attachment (i j) : OpenPatch (E i j) B
   attachingMap (i j) : C(E i j, D i)
   cover_attachments (b : B) : ∃ i j, b ∈ (attachment i j).image
   disjoint_attachments (i) : Pairwise (Disjoint on (fun j => (attachment i j).image))
   comm (i j) (x : E i j) : q.boundaryMap (attachment i j x) = component i (attachingMap i j x)
   basepoint : X
   componentPt : ∀ i, D i
   attachmentPt : ∀ i j, E i j
   basePath : ∀ i j, Arrow basepoint (p.boundaryMap (attachment i j (attachmentPt i j)))
   componentPath : ∀ i j, Arrow (componentPt i) (attachingMap i j (attachmentPt i j))
   preferred : κ

namespace CollarCover
open CylinderComponents
variable {p : Collar X B} {q : Collar Y B} (L : CollarCover p q D E)

private lemma component_unique {x : Y} {i j} (v : x ∈ (L.component i).image)
    (w : x ∈ (L.component j).image) :
    i = j := by
 by_contra h; exact Set.disjoint_left.mp (L.disjoint_components h) v w

lemma isClosed_component (i) : IsClosed (L.component i).image := isOpen_compl_iff.mp (by
  rw [show (L.component i).imageᶜ = ⋃ j : {j : ι // i ≠ j}, (L.component j.val).image from ?w]; exact isOpen_iUnion (fun j => (L.component _).isOpen_image)
  case w =>
    ext x; constructor
    · intro v; obtain ⟨j, e⟩ := L.cover_components x; exact mem_iUnion.mpr ⟨⟨j, fun h => v (h ▸ e)⟩, e⟩
    intro v e; obtain ⟨j, z⟩ := mem_iUnion.mp v; exact j.property (component_unique L e z))

variable [CompactSpace B] [T2Space X] [T2Space Y] [T2Space B]

abbrev cylinderComponent (i) := CylinderComponents.component q (L.component i)

abbrev strip (_ : CollarCover p q D E) (i j) := E i j × symmetricInterval

end CollarCover
end

end OAI.Topology.VanKampen

/-! ## The open cover associated to a collar -/

namespace OAI.Topology.VanKampen

open CollaredEnds Set Function _root_.Topology TopologicalSpace Filter Bicollar.Parameter
  ClosedPushout MappingCylinder CylinderComponents
open scoped VanKampen Function unitInterval
noncomputable section

namespace CollarCover
variable {ι κ X Y B G : Type} {D : ι→Type} {E : ι→κ→Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace B] [∀i, TopologicalSpace (D i)] [∀i j, TopologicalSpace (E i j)]
variable {p : Collar X B} {q : Collar Y B} (L : CollarCover p q D E) [T2Space X] [T2Space Y]
  [T2Space B] [CompactSpace B]

variable [PathConnectedSpace X] [∀i, PathConnectedSpace (D i)] [∀i j, PathConnectedSpace (E i j)]

private instance pathConnected_component (i) : PathConnectedSpace (L.cylinderComponent i) :=
  CylinderComponents.pathConnected_component q (L.component i) (L.isClosed_component i)

private instance : ContractibleSpace symmetricInterval :=
  (convex_Ioo (-1 : ℝ) 1).contractibleSpace ⟨_, midpoint.property⟩

private instance pathConnected_strip (i j) : PathConnectedSpace (L.strip i j) :=
  inferInstanceAs (PathConnectedSpace (E i j×symmetricInterval))

end CollarCover
end

end OAI.Topology.VanKampen
