import OAI.RepresentationTheory.Graded.MatrixLabels
import OAI.RepresentationTheory.Graded.ProductActions

/-!
Dilation groups and reductive actions assigned to slots commute with restriction to smaller sets of
slots.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

namespace SlotSystem

variable (L : SlotSystem J)

abbrev dilationGroup (R : DilationGroup N) (x : J) : DilationGroup (L.slotsAt x → N) :=
  .pi (fun _ => R)

abbrev reductiveAction (K : ReductiveAction R O) (x : J) :
    ReductiveAction (L.dilationGroup R x) (powers O (L.slotsAt x)) :=
  .pi (fun _ => K)

abbrev split (B : SemidirectProduct S R O) (x : J) :
    SemidirectProduct (L.dilationGroup S x) (L.dilationGroup R x) (powers O (L.slotsAt x)) :=
  .pi (fun _ => B)

variable (R)

private theorem dilate_arrow (t : ℂ) : R.DilationMap R (R.dilate t) :=
  ⟨R.dilate_reg t, fun c n => by rw [← R.dilate_mul, ← R.dilate_mul, mul_comm]⟩

def vertexDilationHom {V : Type} (j : Option V) :
    DilationHom (DilationGroup.pi (fun _ : V => R)) R :=
  Option.elim j ⟨_, .one _ _⟩ (fun i => ⟨_, .eval _ i⟩)

private def vertexEvaluation (j : Option (L.slotsAt y)) : DilationHom (L.dilationGroup R y) R :=
  vertexDilationHom R j

variable (T : DilationCharacter J)

def transition (f : x ⟶ y) : DilationHom (L.dilationGroup R y) (L.dilationGroup R x) :=
  ⟨_, DilationGroup.DilationMap.pi fun i => (dilate_arrow R (T.val f)).comp
      (L.vertexEvaluation R (L.loc f i)).arrow⟩

theorem transition_some {f : x ⟶ y} {i : L.slotsAt x} {j : L.slotsAt y}
    (h : L.loc f i = some j) (n : L.slotsAt y → N) :
    (L.transition R T f).groupHom n i = R.dilate (T.val f) (n j) := by
  change R.dilate _ ((L.vertexEvaluation R (L.loc f i)).groupHom n) = _
  rw [h]; rfl

theorem transition_none {f : x ⟶ y} {i : L.slotsAt x}
    (h : L.loc f i = none) (n : L.slotsAt y → N) :
    (L.transition R T f).groupHom n i = 1 := by
  change R.dilate _ ((L.vertexEvaluation R (L.loc f i)).groupHom n) = _
  rw [h]; exact map_one _

theorem transition_id (x : J) :
    L.transition R T (𝟙 x) = .id _ :=
  DilationHom.ext fun _ => funext fun i => by
    rw [L.transition_some R T (L.loc_id i), T.id, R.dilate_one]; rfl

theorem transition_comp (f : x ⟶ y) (g : y ⟶ z) :
    L.transition R T (f ≫ g) = (L.transition R T f).comp (L.transition R T g) := by
  refine DilationHom.ext fun n => funext fun i => ?_
  change _ = (L.transition R T f).groupHom ((L.transition R T g).groupHom n) i
  have e := L.loc_comp f g i
  cases h : L.loc f i with
  | none =>
    rw [h] at e
    rw [L.transition_none R T h, L.transition_none R T e]
  | some j =>
    rw [L.transition_some R T h]
    rw [h, Option.bind_some] at e
    cases h' : L.loc g j with
    | none =>
      rw [L.transition_none R T h', L.transition_none R T (e.trans h'), map_one]
    | some =>
      rw [L.transition_some R T h', L.transition_some R T (e.trans h'), T.mul, R.dilate_mul]

theorem transition_active {f : x ⟶ y} (hf : Active f) (n : L.slotsAt y → N) :
    (L.transition R T f).groupHom n = R.dilate (T.val f) ∘ L.pull hf n :=
  funext fun i => L.transition_some R T (L.loc_active hf i) _

variable {p : x ⟶ a} {q : x ⟶ b}

theorem transition_sourceSlot (hp : Projects p) (n : L.slotsAt a → N) (j : L.slotsAt a) :
    (L.transition R T p).groupHom n (L.sourceSlot hp j) = n j := by
  rw [L.transition_some R T (L.loc_sourceSlot hp j), T.proj hp, R.dilate_one]

theorem transition_other (c : Cuts p q) (n : L.slotsAt a → N) (j : L.slotsAt b) :
    (L.transition R T p).groupHom n (L.sourceSlot c.snd j) = 1 :=
  L.transition_none R T (L.disjoint c.flip j) n

abbrev restrictSlots (hp : Projects p) : DilationHom (L.dilationGroup R x) (L.dilationGroup R a) :=
  ⟨_, DilationGroup.DilationMap.pi fun j => .eval _ (L.sourceSlot hp j)⟩

theorem restrictSlots_id (x : J) :
    L.restrictSlots R (Projects.id_mem x) = .id _ :=
  DilationHom.ext fun n => funext fun i => congrArg n (L.sourceSlot_id i)

theorem restrictSlots_comp {q : a ⟶ b} (hp : Projects p) (hq : Projects q) :
    L.restrictSlots R (Projects.comp_mem p q hp hq) =
      (L.restrictSlots R hq).comp (L.restrictSlots R hp) :=
  DilationHom.ext fun n => funext fun i => congrArg n (L.sourceSlot_comp hp hq i)

theorem transition_square {f : x ⟶ y} {q : y ⟶ b} {g : a ⟶ b}
    (hf : Active f) (hg : Active g) (hp : Projects p) (hq : Projects q)
    (e : f ≫ q = p ≫ g) :
    (L.restrictSlots R hp).comp (L.transition R T f) =
      (L.transition R T g).comp (L.restrictSlots R hq) := by
  have w := congrArg T.val e
  rw [T.mul, T.mul, T.proj hp, T.proj hq, mul_one, one_mul] at w
  refine DilationHom.ext fun n => funext fun i => ?_
  change (L.transition R T f).groupHom n (L.sourceSlot hp i) =
    (L.transition R T g).groupHom (L.part hq n) i
  rw [L.transition_some R T (L.loc_active hf _), L.transition_some R T (L.loc_active hg _),
      w, L.square hf hg hp hq e]

def productDiagram (c : Cuts p q) :
    ProductDiagram (L.dilationGroup R x) (L.dilationGroup R a) (L.dilationGroup R b) where
  l := L.transition R T p
  r := L.transition R T q
  fst := L.restrictSlots R c.fst
  snd := L.restrictSlots R c.snd
  fst_l n := funext (L.transition_sourceSlot R T c.fst n)
  fst_r n := funext (L.transition_other R T c.flip n)
  snd_l n := funext (L.transition_other R T c n)
  snd_r n := funext (L.transition_sourceSlot R T c.snd n)
  commute _ _ := by
    funext i
    obtain ⟨j|j,rfl⟩ := (L.sum c).surjective i
    · rw [sum_inl, Pi.mul_apply, Pi.mul_apply, L.transition_other R T c.flip, one_mul, mul_one]
    · rw [sum_inr, Pi.mul_apply, Pi.mul_apply, L.transition_other R T c, one_mul, mul_one]
  both n := by
    funext i
    obtain ⟨j|j,rfl⟩ := (L.sum c).surjective i
    · rw [sum_inl, Pi.mul_apply, L.transition_other R T c.flip, L.transition_sourceSlot R T, mul_one]; rfl
    · rw [sum_inr, Pi.mul_apply, L.transition_other R T c, L.transition_sourceSlot R T, one_mul]; rfl

end SlotSystem

abbrev ReductiveAction.inverseAction (K : ReductiveAction R O) (g : G) : DilationHom R R :=
  ⟨_, K.arrow g⁻¹⟩

namespace SlotSystem

variable (L : SlotSystem J) (K : ReductiveAction R O) (T : DilationCharacter J)

@[simp] theorem reductiveAction_ad (g : L.slotsAt x → G) (n : L.slotsAt x → N) (i : L.slotsAt x) :
    (L.reductiveAction K x).ad g n i = K.ad (g i) (n i) := rfl

theorem transition_current {f : x ⟶ y} (g : L.slotsAt x → G) (h : L.slotsAt y → G)
    (e : ∀ i j, L.loc f i = some j → g i = h j) :
    ((L.reductiveAction K x).inverseAction g).comp (L.transition R T f) =
      (L.transition R T f).comp ((L.reductiveAction K y).inverseAction h) := by
  refine DilationHom.ext fun n => funext fun i => ?_
  change K.ad (g i)⁻¹ ((L.transition R T f).groupHom n i) =
    (L.transition R T f).groupHom ((L.reductiveAction K y).ad h⁻¹ n) i
  cases w : L.loc f i with
  | none => rw [L.transition_none R T w,L.transition_none R T w,map_one]
  | some j =>
    rw [L.transition_some R T w, L.transition_some R T w, e i j w, K.ad_dilate, reductiveAction_ad,
        Pi.inv_apply]

theorem transition_act {f : x ⟶ y} (hf : Active f) (h : L.slotsAt y → G) :
    ((L.reductiveAction K x).inverseAction (L.pull hf h)).comp (L.transition R T f) =
      (L.transition R T f).comp ((L.reductiveAction K y).inverseAction h) :=
  L.transition_current K T _ _ (fun i _ w =>
    congrArg h (Option.some.inj ((L.loc_active hf i).symm.trans w)))

theorem transition_part {p : x ⟶ a} (hp : Projects p) (g : L.slotsAt x → G) :
    ((L.reductiveAction K x).inverseAction g).comp (L.transition R T p) =
      (L.transition R T p).comp ((L.reductiveAction K a).inverseAction (L.part hp g)) :=
  L.transition_current K T _ _ (fun _ _ w => congrArg g ((L.loc_projects hp ..).mp w))

theorem restrictSlots_part {p : x ⟶ a} (hp : Projects p) (g : L.slotsAt x → G) :
    ((L.reductiveAction K a).inverseAction (L.part hp g)).comp (L.restrictSlots R hp) =
      (L.restrictSlots R hp).comp ((L.reductiveAction K x).inverseAction g) := rfl

end SlotSystem

end

end OAI.RepresentationTheory.Graded
