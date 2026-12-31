module

public import OAI.NumberTheory.Langlands.Additive
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Ultraproduct label kits

For passing entropy geometries to limits with growing registers (P7 EN6).

* `LabelFamily I` fixes an ultrafilter and input kits, and a predicate `ok` (usually,
  the normalized log sizes are bounded) specifying the admissible families.
* `F.kit` is the ultraproduct label kit. A label `A` comes with a representing family
  `A.seq`. Write `A.cls` for the map from element sequences to their limit elements.
* `Replica F` conveniently packages additive labels known to come from families of
  additive labels (with structure at **every** index). Use `R.obj` and `R.seq`.

The reps fields of the unit and product labels are judgmental. For constructors from
raw families see also `OAI.NumberTheory.Langlands.LabelFamily.UltraGerm`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

variable {I : Type}

/-- Context for an ultraproduct kit. -/
structure LabelFamily (I : Type) where
  U : UFrame I
  K : I → LabelKit
  ok : ((i : I) → Lab (K i)) → Prop
  ok_unit : ok (fun i => (K i).unit)
  ok_prod : ∀ {A B}, ok A → ok B → ok (fun i => (A i).prod (B i))

namespace LabelFamily

/-- A label structure for the ultraproduct kit, identifying the label carrier
with the ultraproduct of its representing family. -/
structure LabRep (F : LabelFamily I) (α : Type) where
  seq : (i : I) → Lab (F.K i)
  ok : F.ok seq
  cls : ((i : I) → seq i) → α
  surj : Function.Surjective cls
  eq_iff : ∀ {x y}, cls x = cls y ↔ ∀ᶠ i in F.U.f, x i = y i

namespace LabRep

variable {F : LabelFamily I} {α β : Type}

abbrev unit (F : LabelFamily I) : LabRep F Unit where
  seq i := (F.K i).unit
  ok := F.ok_unit
  cls _ := ()
  surj _ := ⟨fun _ => (), rfl⟩
  eq_iff := ⟨fun _ => Eventually.of_forall fun _ => rfl, fun _ => rfl⟩

abbrev prod (a : LabRep F α) (b : LabRep F β) : LabRep F (α × β) where
  seq i := (a.seq i).prod (b.seq i)
  ok := F.ok_prod a.ok b.ok
  cls p := (a.cls (fun i => (p i).1), b.cls (fun i => (p i).2))
  surj := by
    rintro ⟨x, y⟩
    obtain ⟨u, rfl⟩ := a.surj x
    obtain ⟨v, rfl⟩ := b.surj y
    exact ⟨fun i => (u i, v i), rfl⟩
  eq_iff := by
    intro p q
    rw [Prod.mk.injEq, a.eq_iff, b.eq_iff, ← eventually_and]
    exact eventually_congr (Eventually.of_forall fun _ => Prod.ext_iff.symm)

/-- Closure of injectivity under representation in the backward direction. -/
theorem inj (a : LabRep F α) (b : LabRep F β)
    (f : α → β) (g : (i : I) → a.seq i → b.seq i)
    (hg : ∀ x, f (a.cls x) = b.cls (fun i => g i (x i))) (hf : Function.Injective f) :
    ∀ᶠ i in F.U.f, Function.Injective (g i) := by
  simp only [Function.Injective, F.U.eventually_forall]
  intro x y
  rw [Ultrafilter.eventually_imp, ← b.eq_iff, ← hg, ← hg, ← a.eq_iff]
  exact fun h => hf h

theorem eventually_surj (a : LabRep F α) (b : LabRep F β)
    (f : α → β) (g : (i : I) → a.seq i → b.seq i)
    (hg : ∀ x, f (a.cls x) = b.cls (fun i => g i (x i))) (hf : Function.Surjective f) :
    ∀ᶠ i in F.U.f, Function.Surjective (g i) := by
  simp only [Function.Surjective, F.U.eventually_forall]
  intro y
  obtain ⟨x₀, hx₀⟩ := hf (b.cls y)
  obtain ⟨x, rfl⟩ := a.surj x₀
  rw [hg, b.eq_iff] at hx₀
  exact hx₀.mono fun i h => ⟨x i, h⟩

end LabRep

/-- Ultraproduct label kit. Maps are the internal maps. -/
abbrev kit (F : LabelFamily I) : LabelKit where
  Str := F.LabRep
  rawUnit := LabRep.unit F
  rawProd := LabRep.prod
  test a b f :=
    ∃ g : (i : I) → Lab.Map (a.seq i) (b.seq i),
      ∀ x, f (a.cls x) = b.cls (fun i => g i (x i))
  nonempty a := (inferInstance : Nonempty ((i : I) → a.seq i)).map a.cls
  test_id a := ⟨fun _ => .id _, fun _ => rfl⟩
  test_comp := by
    rintro _ _ _ _ _ _ g f ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun i => (u i).comp (v i), fun x => (congrArg g (hv x)).trans (hu _)⟩
  test_const a b y := by
    obtain ⟨v, rfl⟩ := b.surj y
    exact ⟨fun i => .const _ _ (v i), fun _ => rfl⟩
  test_fst a b := ⟨fun _ => .fst _ _, fun _ => rfl⟩
  test_snd a b := ⟨fun _ => .snd _ _, fun _ => rfl⟩
  test_pair := by
    rintro _ _ _ _ _ _ _ _ ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun i => (u i).pair (v i), fun x => Prod.ext (hu x) (hv x)⟩
  test_symm := by
    rintro _ _ a b e ⟨g, hg⟩
    have h : ∀ᶠ i in F.U.f, ∃ f : Lab.Map (b.seq i) (a.seq i),
        Function.RightInverse (⇑f) (g i) := by
      filter_upwards [a.inj b _ (fun i => ⇑(g i)) hg e.injective,
        a.eventually_surj b _ (fun i => ⇑(g i)) hg e.surjective] with i hi hs
      let d := Equiv.ofBijective (g i) ⟨hi, hs⟩
      have hmap : (a.seq i).IsMap (b.seq i) d := (g i).isMap
      exact ⟨⟨d.symm, hmap.symm⟩, d.apply_symm_apply⟩
    let : ∀ i, Nonempty (Lab.Map (b.seq i) (a.seq i)) := fun i =>
      ⟨.const _ _ (Classical.ofNonempty)⟩
    obtain ⟨f, hf⟩ := F.U.eventually_exists.mp h
    refine ⟨f, fun y => ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, hg, b.eq_iff]
    exact hf.mono fun i hi => (hi _).symm

end LabelFamily

variable {F : LabelFamily I}

namespace Lab

variable (A : Lab F.kit)

/-- Representing family. -/
abbrev seq (i : I) : Lab (F.K i) :=
  LabelFamily.LabRep.seq A.str i

/-- Class of an element-sequence in the ultraproduct. -/
abbrev cls (x : (i : I) → A.seq i) : A :=
  LabelFamily.LabRep.cls A.str x

lemma ok_seq : F.ok A.seq := LabelFamily.LabRep.ok A.str

lemma surjective_cls : Function.Surjective A.cls := LabelFamily.LabRep.surj A.str

lemma cls_eq_iff {x y} : A.cls x = A.cls y ↔ ∀ᶠ i in F.U.f, x i = y i :=
  LabelFamily.LabRep.eq_iff A.str

/-- Representation of a raw function. -/
def Reps (B : Lab F.kit) (f : A → B) (g : (i : I) → A.seq i → B.seq i) : Prop :=
  ∀ x, f (A.cls x) = B.cls (fun i => g i (x i))

end Lab

open Lab

/-- An additive label given as an ultraproduct of additive labels. -/
structure Replica (F : LabelFamily I) where
  seq : (i : I) → ALab (F.K i)
  ok : F.ok (fun i => (seq i).lab)
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  cls : ((i : I) → seq i) → carrier
  surjective_cls : Function.Surjective cls
  cls_eq_iff : ∀ {x y}, cls x = cls y ↔ ∀ᶠ i in F.U.f, x i = y i
  cls_add : ∀ x y, cls (x + y) = cls x + cls y

attribute [instance] Replica.addCommGroup

namespace Replica

variable (R S : Replica F)

def clsHom : ((i : I) → R.seq i) →+ R.carrier :=
  AddMonoidHom.mk' R.cls R.cls_add

@[simp] lemma cls_zero : R.cls 0 = 0 := map_zero R.clsHom

@[simp] lemma cls_neg (x) : R.cls (-x) = -R.cls x := map_neg R.clsHom x

@[simp] lemma cls_sub (x y) : R.cls (x - y) = R.cls x - R.cls y := map_sub R.clsHom x y

attribute [simp] cls_add

/-- Additive label in the limit. -/
abbrev obj : ALab F.kit where
  carrier := R.carrier
  str := (⟨fun i => (R.seq i).lab, R.ok, R.cls, R.surjective_cls, R.cls_eq_iff⟩ :
    F.LabRep R.carrier)
  plus := ⟨fun i => ⟨_, (R.seq i).plus⟩,
    fun x => (R.cls_add (fun i => (x i).1) (fun i => (x i).2)).symm⟩
  minus := ⟨fun i => ⟨_, (R.seq i).minus⟩, fun x => (R.cls_neg x).symm⟩

abbrev unit (F : LabelFamily I) : Replica F where
  seq i := (F.K i).aunit
  ok := F.ok_unit
  carrier := Unit
  cls _ := ()
  surjective_cls _ := ⟨fun _ => (), rfl⟩
  cls_eq_iff := ⟨fun _ => Eventually.of_forall fun _ => rfl, fun _ => rfl⟩
  cls_add _ _ := rfl

abbrev prod : Replica F where
  seq i := (R.seq i).prod (S.seq i)
  ok := F.ok_prod R.ok S.ok
  carrier := R.carrier × S.carrier
  cls p := (R.cls (fun i => (p i).1), S.cls (fun i => (p i).2))
  surjective_cls := (R.obj.lab.prod S.obj.lab).surjective_cls
  cls_eq_iff := (R.obj.lab.prod S.obj.lab).cls_eq_iff
  cls_add p q :=
    Prod.ext (R.cls_add (fun i => (p i).1) (fun i => (q i).1))
      (S.cls_add (fun i => (p i).2) (fun i => (q i).2))

example : (R.prod S).obj = R.obj.prod S.obj := rfl

end Replica

end OAI.NumberTheory.Langlands
