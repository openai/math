module

public import OAI.NumberTheory.Langlands.Hyper.Extn.Boundary

/-!
# Classes via transition cocycles

Covers (`Rooms`) are locally inhabited presheaves of choices.
Transitions are additive-valued cocycles (difference second minus first).
They correspond precisely to maps out of the augmentation kernel `diff` of
the free presheaf on the cover. Thus their class in H¹ is immediate:
use the connecting class of the augmentation and postcompose. This is our
definition of Čech class. (I.e., on the truncated augmented resolution,
we use the cocycle sending edge (a,b) to that difference; the augmentation kernel
is the Čech edges modulo triangles.) In particular `classOne_boundary`:
if the differences are those of lifts in an extension, the class is
exactly the connecting class (P3 §22 conventions).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {A : Sys k C}


/-- Cover in presheaf form. -/
structure Rooms (J : GrothendieckTopology C) where
  chamber : C → Type 1
  res {X Y : C} (f : X ⟶ Y) : chamber Y → chamber X
  id (X x) : res (𝟙 X) x = x
  comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    res (f ≫ g) x = res f (res g x)
  cover (X) : Loc J fun Y (_ : Y ⟶ X) => Nonempty (chamber Y)

namespace Rooms

variable (r s : Rooms J)

structure Map where
  send (X) : r.chamber X → s.chamber X
  res {X Y} (u : X ⟶ Y) (y) : s.res u (send Y y) = send X (r.res u y)

structure Transition (A : Sys k C) where
  step (X) : r.chamber X → r.chamber X → A.obj X
  res {X Y} (u : X ⟶ Y) (a b) : A.res u (step Y a b) = step X (r.res u a) (r.res u b)
  add (X a b c) : step X a c = step X a b + step X b c

def prod : Rooms J where
  chamber X := r.chamber X × s.chamber X
  res u v := (r.res u v.1, s.res u v.2)
  id _ _ := Prod.ext (r.id ..) (s.id ..)
  comp _ _ _ := Prod.ext (r.comp ..) (s.comp ..)
  cover X := ((r.cover X).and (s.cover X)).mono (by
    rintro _ _ ⟨⟨x⟩,⟨y⟩⟩; exact ⟨(x,y)⟩)

def fst : (r.prod s).Map r := ⟨fun _ => Prod.fst, fun _ _ => rfl⟩
def snd : (r.prod s).Map s := ⟨fun _ => Prod.snd, fun _ _ => rfl⟩

variable {X : C} (k)
variable {M : Type*} [AddCommGroup M]

abbrev points (X) := r.chamber X →₀ k

def pt (x : r.chamber X) : r.points k X := Finsupp.single x 1

def linear [Module k M] (f : r.chamber X → M) :
    r.points k X →ₗ[k] M := Finsupp.linearCombination k f

@[simp] lemma linear_pt [Module k M] (f : r.chamber X → M) (x) :
    r.linear k f (r.pt k x) = f x :=
  (Finsupp.linearCombination_single ..).trans (one_smul _ _)

variable {k} [Module k M] in
lemma unique {f g : r.points k X →ₗ[k] M}
    (h : ∀ x, f (r.pt k x) = g (r.pt k x)) : f = g :=
  Finsupp.lhom_ext' (fun x => LinearMap.ext_ring (h x))

abbrev free : Sys k C where
  obj := r.points k
  res u := r.linear k (fun y => r.pt k (r.res u y))
  res_id _ := r.unique fun _ => by rw [linear_pt,id]; rfl
  res_comp _ _ z := by
    rw [← LinearMap.comp_apply]
    exact LinearMap.congr_fun (r.unique (fun _ => by
      simp only [LinearMap.comp_apply,linear_pt,comp])) z

@[simp] lemma res_pt {Y : C} (u : X ⟶ Y) (y) :
    (r.free k).res u (r.pt k y) = r.pt k (r.res u y) := linear_pt ..

variable {k}

def enact (f : ∀ X, r.chamber X → A.obj X)
    (h : ∀ {X Y} (u : X ⟶ Y) (y), A.res u (f Y y) = f X (r.res u y)) :
    (r.free k).Hom A :=
  .mk (fun X => r.linear k (f X)) (fun u z => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
    exact LinearMap.congr_fun (r.unique (fun _ => by
      simp only [LinearMap.comp_apply, linear_pt,h])) z)

@[simp] lemma enact_pt (f : ∀ X, r.chamber X → A.obj X) (h x) :
    (r.enact f h).app X (r.pt k x) = f X x := linear_pt ..

variable (k)

def aug : (r.free k).Hom (scalars k C) :=
  r.enact (fun _ _ => .up 1) (fun _ _ => rfl)

@[simp] lemma aug_pt (x) : (r.aug k).app X (r.pt k x) = .up 1 := enact_pt ..

abbrev diff : Sys k C where
  obj X := LinearMap.ker ((r.aug k).app X)
  res u := ((r.free k).res u).restrict (fun _ h =>
    by rw [LinearMap.mem_ker, ← (r.aug k).natural, LinearMap.mem_ker.mp h,map_zero])
  res_id _ := LinearMap.ext (fun x => Subtype.ext
    (LinearMap.congr_fun ((r.free k).res_id _) x.val))
  res_comp _ _ x := Subtype.ext ((r.free k).res_comp _ _ x.val)

def edge (a b : r.chamber X) : (r.diff k).obj X :=
  ⟨r.pt k b - r.pt k a, by rw [LinearMap.mem_ker,map_sub,aug_pt,aug_pt,sub_self]⟩

lemma res_edge {Y} (u : X ⟶ Y) (a b) :
    (r.diff k).res u (r.edge k a b) = r.edge k (r.res u a) (r.res u b) := by
  refine Subtype.ext ?_
  change (r.free k).res u (_ - _) = _
  rw [map_sub,res_pt,res_pt]; rfl

def extn : Extn J (r.diff k) (r.free k) (scalars k C) where
  i := .mk (fun _ => Submodule.subtype _) (fun _ _ => rfl)
  p := r.aug k
  inj _ := Subtype.val_injective
  zero _ x := x.prop
  exact _ x hx := ⟨⟨x,hx⟩,rfl⟩
  surj x := (r.cover _).mono (by
    rintro _ _ ⟨a⟩
    refine ⟨x.down • r.pt k a,?_⟩
    rw [map_smul,aug_pt]
    exact ULift.ext _ _ (mul_one x.down))

variable {k}

private lemma back (a : r.chamber X) (x : (r.diff k).obj X) :
    r.linear k (r.edge k a) x.val = x := by
  have e : (r.extn k).i.app X ∘ₗ r.linear k (r.edge k a) =
      .id - (ULift.moduleEquiv.toLinearMap.smulRight (r.pt k a)) ∘ₗ (r.aug k).app X :=
    r.unique (fun b => by
      rw [LinearMap.comp_apply, linear_pt, LinearMap.sub_apply,LinearMap.comp_apply,aug_pt]
      change _ = r.pt k b - (1:k) • r.pt k a
      rw [one_smul]
      rfl)
  apply (r.extn k).inj
  rw [← LinearMap.comp_apply,e,LinearMap.sub_apply,LinearMap.comp_apply,
    LinearMap.mem_ker.mp x.prop,map_zero,sub_zero]
  rfl

lemma edge_unique [Module k M] {f g : (r.diff k).obj X →ₗ[k] M}
    (h : ∀ a b, f (r.edge k a b) = g (r.edge k a b)) : f = g := by
  cases isEmpty_or_nonempty (r.chamber X) with
  | inl hem =>
    exact LinearMap.ext fun x => by
      rw [show x = 0 from Subtype.ext (Finsupp.ext fun y => isEmptyElim y)]
      rw [map_zero,map_zero]
  | inr hne =>
    obtain ⟨a⟩ := hne
    refine LinearMap.ext fun x => ?_
    rw [← back r a x, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
    exact LinearMap.congr_fun (r.unique (fun _ => by
      simp only [LinearMap.comp_apply,linear_pt,h])) _

variable {r s}

namespace Transition
variable (t : r.Transition A)

private lemma exists_fiber (X) :
    ∃ f : (r.diff k).obj X →ₗ[k] A.obj X, ∀ a b, f (r.edge k a b) = t.step X a b := by
  cases isEmpty_or_nonempty (r.chamber X) with
  | inl hem => exact ⟨0,fun a => isEmptyElim a⟩
  | inr hne =>
    obtain ⟨c⟩ := hne
    refine ⟨r.linear k (t.step X c) ∘ₗ (r.extn k).i.app X, fun a b => ?_⟩
    change r.linear k _ (_ - _) = _
    rw [map_sub,linear_pt,linear_pt,t.add X c a b,add_sub_cancel_left]

private lemma exists_hom :
    ∃ f : (r.diff k).Hom A, ∀ X a b, f.app X (r.edge k a b) = t.step X a b := by
  choose f hf using t.exists_fiber
  refine ⟨.mk f ?_,hf⟩
  intro X Y u y
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  exact LinearMap.congr_fun (r.edge_unique (fun _ _ => by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,res_edge,hf,hf,t.res])) _

@[no_expose] def hom : (r.diff k).Hom A := t.exists_hom.choose

lemma hom_edge (X a b) : t.hom.app X (r.edge k a b) = t.step X a b :=
  t.exists_hom.choose_spec X a b

variable [CharZero k]

/-- Čech class. -/
def classOne : HOne J A :=
  ExtOne.post t.hom ((r.extn k).boundary (.id _))

/-- If these are exactly differences of lifts, the class is the connecting class. -/
lemma classOne_boundary {E B : Sys k C} (e : Extn J A E B)
    (p : (scalars k C).Hom B)
    (l : ∀ X, r.chamber X → E.obj X)
    (h : ∀ {X Y} (u : X ⟶ Y) (y), E.res u (l Y y) = l X (r.res u y))
    (hp : ∀ X a, e.p.app X (l X a) = p.app X (.up 1))
    (hi : ∀ X a b, e.i.app X (t.step X a b) = l X b - l X a) :
    t.classOne = e.boundary p := by
  refine (r.extn k).natural e t.hom (r.enact l h) p ?_ ?_ (.id _)
  · intro X
    exact LinearMap.congr_fun (r.edge_unique (f := (r.enact l h).app X ∘ₗ (r.extn k).i.app X)
      (g := e.i.app X ∘ₗ t.hom.app X) (fun a b => by
        rw [LinearMap.comp_apply,LinearMap.comp_apply,hom_edge,hi]
        change (r.enact l h).app X (_ - _) = _
        rw [map_sub,enact_pt,enact_pt]))
  · intro X x
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
    exact LinearMap.congr_fun (r.unique (fun _ => by
      rw [LinearMap.comp_apply,LinearMap.comp_apply,enact_pt,hp]
      exact congrArg _ (r.aug_pt k _).symm)) _

lemma classOne_add (t₁ t₂ : r.Transition A)
    (he : ∀ X a b, t.step X a b = t₁.step X a b + t₂.step X a b) :
    t.classOne = t₁.classOne + t₂.classOne := by
  have e : t.hom = t₁.hom + t₂.hom := by
    refine Cycle.ext fun X x => LinearMap.congr_fun (r.edge_unique (fun _ _ => ?_)) _
    rw [Cycle.add_app, LinearMap.add_apply, hom_edge,hom_edge,hom_edge,he]
  unfold classOne
  rw [e]
  exact Subtype.ext (LinearMap.congr_fun (H.post_add _ _) _)

lemma classOne_post {B} (f : A.Hom B) (t' : r.Transition B)
    (he : ∀ X a b, f.app X (t.step X a b) = t'.step X a b) :
    ExtOne.post f t.classOne = t'.classOne := by
  have e : f.pre t.hom = t'.hom := by
    refine Cycle.ext fun X x => LinearMap.congr_fun (r.edge_unique (fun _ _ => ?_)) _
    rw [Cycle.pre_app, LinearMap.comp_apply, hom_edge, hom_edge, he]
  unfold classOne
  rw [← e]
  exact Subtype.ext (H.post_post _ _ _)

lemma classOne_refine (w : r.Map s) (t' : s.Transition A)
    (he : ∀ X a b, t.step X a b = t'.step X (w.send X a) (w.send X b)) :
    t.classOne = t'.classOne := by
  let e : r.Transition (s.diff k) :=
  { step := fun X a b => s.edge k (w.send X a) (w.send X b)
    res := fun _ _ _ => by rw [res_edge, w.res, w.res]
    add := fun X a b c => Subtype.ext (by
      change _ - _ = (s.pt k (w.send X b) - _) + (_ - _)
      rw [add_comm, sub_add_sub_cancel]) }
  have ef : e.classOne = (s.extn k).boundary (.id _) :=
    e.classOne_boundary (s.extn k) (.id _) (fun X a => s.pt k (w.send X a))
      (fun _ _ => by rw [res_pt,w.res]) (fun _ _ => aug_pt ..) (fun _ _ _ => rfl)
  rw [← e.classOne_post t'.hom t (fun _ _ _ => (t'.hom_edge ..).trans (he ..).symm),ef]
  rfl

end Transition

def Transition.on (t : s.Transition A) (w : r.Map s) : r.Transition A where
  step X a b := t.step X (w.send X a) (w.send X b)
  res _ _ _ := by rw [t.res,w.res,w.res]
  add _ _ _ _ := t.add ..

lemma Transition.classOne_zero [CharZero k] (t : r.Transition A)
    (m : ∀ X, r.chamber X → A.obj X)
    (h : ∀ {X Y} (u : X ⟶ Y) (y), A.res u (m Y y) = m X (r.res u y))
    (he : ∀ X a b, t.step X a b = m X b - m X a) :
    t.classOne = 0 := by
  let e : Extn J A A (Sys.const k C (Fin 0 → ULift.{1} k)) :=
  { i := .id _
    p := 0
    inj := fun _ _ _ h => h
    zero := fun _ _ => rfl
    exact := fun _ x _ => ⟨x,rfl⟩
    surj := fun _ => .all (fun _ _ => ⟨0,funext (fun i => Fin.elim0 i)⟩) }
  rw [t.classOne_boundary e 0 m h (fun _ _ => rfl) he, map_zero]

lemma Transition.classOne_congr [CharZero k] (t t' : r.Transition A)
    (m : ∀ X, r.chamber X → A.obj X)
    (h : ∀ {X Y} (u : X ⟶ Y) (y), A.res u (m Y y) = m X (r.res u y))
    (he : ∀ X a b, t.step X a b = t'.step X a b + (m X b - m X a)) :
    t.classOne = t'.classOne := by
  let d : r.Transition A :=
  { step := fun X a b => m X b - m X a
    res := fun _ _ _ => by rw [map_sub,h,h]
    add := fun _ _ _ _ => by rw [add_comm, sub_add_sub_cancel] }
  rw [t.classOne_add t' d he,d.classOne_zero m h (fun _ _ _ => rfl), add_zero]

variable {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D}
  {F : D ⥤ C}

def pull (r : Rooms J) (h : Lifts F K J) : Rooms K where
  chamber X := r.chamber (F.obj X)
  res u := r.res (F.map u)
  id _ _ := by rw [F.map_id,r.id]
  comp _ _ _ := by rw [F.map_comp,r.comp]
  cover X := (r.cover (F.obj X)).restrict h

def Transition.pull (t : r.Transition A) (h : Lifts F K J) :
    (r.pull h).Transition (A.pull F) :=
  ⟨fun _ => t.step _, fun _ => t.res _, fun _ => t.add _⟩

private lemma restrict_boundary_post [CharZero k] {E B R} (e : Extn J A E B)
    (h : Lifts F K J) (f : A.Hom R)
    (e' : Extn K (A.pull F) (E.pull F) (B.pull F))
    (f' : (A.pull F).Hom (R.pull F)) (he : e.pull h = e') (hf : f.pull F = f') :
    ExtOne.restrict h (ExtOne.post f (e.boundary (.id _))) =
      ExtOne.post f' (e'.boundary (.id _)) := by
  subst e' f'
  refine Eq.trans ?_ (congrArg (ExtOne.post (f.pull F)) (e.restrict_boundary h (.id _)))
  exact Subtype.ext (H.pull_post _ _ _)

lemma Transition.classOne_pull [CharZero k] (t : r.Transition A) (h : Lifts F K J) :
    ExtOne.restrict h t.classOne = (t.pull h).classOne := by
  have hm : t.hom.pull F = (t.pull h).hom := by
    refine Cycle.ext fun X x =>
      LinearMap.congr_fun ((r.pull h).edge_unique (fun a b => ?_)) _
    exact (t.hom_edge (F.obj X) a b).trans ((t.pull h).hom_edge X a b).symm
  exact restrict_boundary_post (r.extn k) h t.hom
    ((r.pull h).extn k) (t.pull h).hom rfl hm

end Rooms
end OAI.NumberTheory.Langlands.Hyper
