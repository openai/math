module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShell
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Shell class by excision

Given a contravariant functor P on spaces with values in cochain
complexes, satisfying closed excision on suitable spaces, we obtain
a distinguished cohomology class from a shell of closed sets.

The class is relative to a union of faces, `front`. The remaining
face is `last`, its intersection with `front` is `seam`.

Definition by recursion (see `IsClass`, `isClass_zero`, `isClass_succ`):
* Degree 0: seam empty. Pick a constant on last.
* Degree r+1: take the absolute class in degree r on the seam.
  Boundary map gives a class on (last,seam), hence by excision
  a class relative to front.

Existence and uniqueness, naturality both in coefficients and in
space with shell.

This applies to sheaf cohomology on all spaces, as well as singular
cohomology in our good situations. In particular the recursion is
useful for effectivity, while enabling comparison in settings with
no regularity assumptions.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Shell
open Cx (fiber NatX)
open Opposite

universe u v

abbrev Theory := TopCat.{0}ᵒᵖ ⥤ Cx.{u}

variable (P : Theory) (Q : Theory)
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev value (X : Type) [TopologicalSpace X] := P.obj (op (.of X))

abbrev res (f : C(X, Y)) : value P Y ⟶ₖ value P X :=
  P.map (TopCat.ofHom f).op

theorem res_comp (g : C(Y, Z)) (f : C(X, Y)) :
    res P (g.comp f) = (res P f).comp (res P g) :=
  P.map_comp (TopCat.ofHom g).op (TopCat.ofHom f).op

abbrev Seed := (value P Unit).H 0

def stop (X : Type) [TopologicalSpace X] : C(X, Unit) := .const _ ()

variable {r : ℕ} (S : Shell r X)

def incFront : C(S.front, X) :=
  ⟨_, continuous_subtype_val⟩

def incLast : C(S.last, X) :=
  ⟨_, continuous_subtype_val⟩

def toFront : C(S.seam, S.front) :=
  ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

def toLast : C(S.seam, S.last) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

abbrev rel := fiber (res P S.incFront)
abbrev part := fiber (res P S.toLast)
abbrev abs : S.rel P ⟶ₖ value P X := fiber.π _
abbrev Group := (S.rel P).H r

def exc : S.rel P ⟶ₖ S.part P :=
  fiber.map (res P S.incLast) (res P S.toFront) (by rw [← res_comp, ← res_comp]; rfl)

def edge : S.rel P ⟶ₖ value P S.last := (fiber.π _).comp (S.exc P)

theorem rise (r : ℕ) : (r:ℤ) + 1 = ((r+1 : ℕ) : ℤ) := by simp

def seamBoundary (T : Shell (r+1) X) :
    T.smaller.Group P →+ (T.part P).H ((r+1 : ℕ) : ℤ) :=
  (fiber.δ _ (rise r)).comp ((T.smaller.abs P).H r)

def IsClass (a : Seed P) :
    {r : ℕ} → {X : Type} → [TopologicalSpace X] → (T : Shell r X) → T.Group P → Prop
  | 0, _, _, T, x => (T.edge P).H 0 x = (res P (stop T.last)).H 0 a
  | r+1, _, _, T, x => ∃ y, IsClass a T.smaller y ∧
      (T.exc P).H ((r+1 : ℕ) : ℤ) x = T.seamBoundary P y

lemma isClass_zero (a : Seed P) (T : Shell 0 X) (x : T.Group P) :
    T.IsClass P a x ↔ (T.edge P).H 0 x = (res P (stop T.last)).H 0 a := by
  rw [IsClass]

lemma isClass_succ (a : Seed P) (T : Shell (r+1) X) (x : T.Group P) :
    T.IsClass P a x ↔ ∃ y, T.smaller.IsClass P a y ∧
      (T.exc P).H ((r+1 : ℕ) : ℤ) x = T.seamBoundary P y := by
  rw [IsClass]

/-! ### Existence and uniqueness -/

variable (R : TopCat.{0} → Prop)

structure Nice : Prop where
  main : R (.of X)
  front : R (.of S.front)
  last : R (.of S.last)
  seam : R (.of S.seam)

def Regular :
    {r : ℕ} → {X : Type} → [TopologicalSpace X] → Shell r X → Prop
  | 0, _, _, T => T.Nice R
  | _+1, _, _, T => T.Nice R ∧ Regular T.smaller

lemma regular_zero (T : Shell 0 X) : T.Regular R ↔ T.Nice R := by rw [Regular]

lemma regular_succ (T : Shell (r+1) X) :
    T.Regular R ↔ T.Nice R ∧ T.smaller.Regular R := by rw [Regular]

lemma Regular.nice {S : Shell r X} {R} (h : S.Regular R) : S.Nice R := by
  cases r with
  | zero => exact (regular_zero ..).mp h
  | succ r => exact ((regular_succ ..).mp h).1

lemma regular_true : S.Regular (fun _ => True) := by
  induction r generalizing X with
  | zero => rw [regular_zero]; constructor <;> trivial
  | succ r ih => rw [regular_succ]; exact ⟨by constructor <;> trivial, ih _⟩

structure Excisive : Prop where
  exc {r : ℕ} {X : Type} [TopologicalSpace X] (T : Shell r X) :
    T.Nice R → (T.exc P).Qiso
  vacuous (X : Type) [TopologicalSpace X] [IsEmpty X] :
    R (.of X) → (value P X).Acyclic

variable {P Q R}

lemma Excisive.of_all (e : Excisive P (fun _ => True)) : Excisive P R where
  exc S _ := e.exc S S.regular_true.nice
  vacuous X _ _ _ := e.vacuous X trivial

lemma Excisive.edge (e : Excisive P R) (T : Shell 0 X) (h : T.Nice R) :
    (T.edge P).Qiso := by
  have q : (fiber.π (res P T.toLast)).Qiso :=
    (fiber.les _).bijective_f_iff.mpr (e.vacuous _ h.seam)
  exact q.comp (e.exc T h)

theorem existsUnique_class (e : Excisive P R) (a : Seed P) (h : S.Regular R) :
    ∃! x, S.IsClass P a x := by
  induction r generalizing X with
  | zero =>
    have b := e.edge S h.nice 0
    obtain ⟨x, hx⟩ := b.2 ((res P (stop S.last)).H 0 a)
    refine ⟨x, (S.isClass_zero ..).mpr hx, ?_⟩
    exact fun y hy => b.1 (((S.isClass_zero ..).mp hy).trans hx.symm)
  | succ r ih =>
    rw [regular_succ] at h
    obtain ⟨y, hy, uy⟩ := ih _ h.2
    have b := e.exc S h.1 ((r+1 : ℕ) : ℤ)
    obtain ⟨x, hx⟩ := b.2 (S.seamBoundary P y)
    refine ⟨x, (S.isClass_succ ..).mpr ⟨y, hy, hx⟩, ?_⟩
    intro x' hx'
    obtain ⟨y', hy', hx'⟩ := (S.isClass_succ ..).mp hx'
    exact b.1 (by rw [hx', hx, uy y' hy'])

/-- Evaluate cohomology square. -/
lemma Hsq {A : Cx} {B : Cx} {C : Cx} {D : Cx} {a : A ⟶ₖ B} {b : C ⟶ₖ D}
    {f : A ⟶ₖ C} {g : B ⟶ₖ D} (w : b.comp f = g.comp a)
    {i} (x : A.H i) : b.H i (f.H i x) = g.H i (a.H i x) := by
  simpa using congrArg (fun u => Cx.Hom.H u i x) w

private lemma fiber_map_congr {A : Cx} {B : Cx} {C : Cx} {D : Cx}
    {f : A ⟶ₖ B} {g : C ⟶ₖ D} {a a' : A ⟶ₖ C} {b b' : B ⟶ₖ D} {w w'}
    (ha : a = a') (hb : b = b') :
    fiber.map (f := f) (g := g) a b w = fiber.map a' b' w' := by subst_vars; rfl

/-! ### Naturality in the coefficients -/

section
variable (u : NatX P Q)

abbrev atSpace (X : Type) [TopologicalSpace X] : value P X ⟶ₖ value Q X :=
  u.app (op (.of X))

lemma atSpace_comm (f : C(X, Y)) :
    (res Q f).comp (atSpace u Y) = (atSpace u X).comp (res P f) :=
  u.naturality (TopCat.ofHom f).op

def post : S.rel P ⟶ₖ S.rel Q :=
  fiber.map _ _ (atSpace_comm u S.incFront)

def postPart : S.part P ⟶ₖ S.part Q :=
  fiber.map _ _ (atSpace_comm u S.toLast)

lemma exc_post :
    (S.exc Q).comp (S.post u) = (S.postPart u).comp (S.exc P) := by
  rw [post, postPart, exc, exc, fiber.map_comp, fiber.map_comp]
  exact fiber_map_congr (atSpace_comm ..) (atSpace_comm ..)

lemma edge_post :
    (S.edge Q).comp (S.post u) = (atSpace u S.last).comp (S.edge P) := by
  rw [edge, Cx.Hom.comp_assoc, exc_post]
  rfl

lemma abs_post :
    (S.abs Q).comp (S.post u) = (atSpace u X).comp (S.abs P) := rfl

lemma seamBoundary_post (T : Shell (r+1) X) (x : T.smaller.Group P) :
    T.seamBoundary Q ((T.smaller.post u).H r x) =
      (T.postPart u).H ((r+1 : ℕ) : ℤ) (T.seamBoundary P x) := by
  simp only [seamBoundary, AddMonoidHom.comp_apply]
  rw [Hsq (T.smaller.abs_post u)]
  exact fiber.naturality _ _ (atSpace_comm u T.toLast) _ _

theorem IsClass.post {S : Shell r X}
    {a : Seed P} {b : Seed Q} (hab : (atSpace u Unit).H 0 a = b)
    {x : S.Group P} (h : S.IsClass P a x) :
    S.IsClass Q b ((S.post u).H r x) := by
  induction r generalizing X with
  | zero =>
    rw [isClass_zero] at h ⊢
    exact (Hsq (i := 0) (S.edge_post u) x).trans <| by rw [h, ← hab, Hsq (atSpace_comm ..)]
  | succ r ih =>
    rw [isClass_succ] at h ⊢
    obtain ⟨y, hy, he⟩ := h
    exact ⟨_, ih hy, by rw [Hsq (S.exc_post u), he, seamBoundary_post]⟩

lemma excisive_iff (hu : ∀ (X : Type) [TopologicalSpace X],
    R (.of X) → (atSpace u X).Qiso) :
    Excisive P R ↔ Excisive Q R := by
  have ex {r : ℕ} {X : Type} [TopologicalSpace X]
      (T : Shell r X) (h : T.Nice R) : (T.exc P).Qiso ↔ (T.exc Q).Qiso := by
    have q : (T.post u).Qiso := fiber.qiso_map _ (hu _ h.main) (hu _ h.front)
    have q' : (T.postPart u).Qiso := fiber.qiso_map _ (hu _ h.last) (hu _ h.seam)
    exact ⟨fun a => q.cancel_right (by rw [exc_post]; exact q'.comp a),
      fun a => q'.cancel_left (by rw [← exc_post]; exact a.comp q)⟩
  constructor
  · intro e
    constructor
    · intro _ _ _ T h; exact (ex T h).mp (e.exc T h)
    · intro X _ _ h i
      have := e.vacuous X h i
      exact (hu X h i).2.subsingleton
  · intro e
    constructor
    · intro _ _ _ T h; exact (ex T h).mpr (e.exc T h)
    · intro X _ _ h i
      have := e.vacuous X h i
      exact (hu X h i).1.subsingleton

end

/-! ### Naturality in the shell -/

variable (P) {S} {T : Shell r Y}

def pullFront (f : C(X, Y)) (hf : S.Maps T f) : C(S.front, T.front) :=
  ⟨fun x => ⟨f x, hf.front x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pullLast (f : C(X, Y)) (hf : S.Maps T f) : C(S.last, T.last) :=
  ⟨fun x => ⟨f x, hf _ x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pullSeam (f : C(X, Y)) (hf : S.Maps T f) : C(S.seam, T.seam) :=
  ⟨fun x => ⟨f x, hf.seam x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

def pullRel (f : C(X, Y)) (hf : S.Maps T f) : T.rel P ⟶ₖ S.rel P :=
  fiber.map (res P f) (res P (pullFront f hf)) (by rw [← res_comp, ← res_comp]; rfl)

def pullPart (f : C(X, Y)) (hf : S.Maps T f) : T.part P ⟶ₖ S.part P :=
  fiber.map (res P (pullLast f hf)) (res P (pullSeam f hf))
    (by rw [← res_comp, ← res_comp]; rfl)

lemma exc_pullRel (f : C(X, Y)) (hf : S.Maps T f) :
    (S.exc P).comp (pullRel P f hf) = (pullPart P f hf).comp (T.exc P) := by
  rw [pullRel, pullPart, exc, exc, fiber.map_comp, fiber.map_comp]
  apply fiber_map_congr <;> rw [← res_comp, ← res_comp] <;> rfl

lemma edge_pullRel (f : C(X, Y)) (hf : S.Maps T f) :
    (S.edge P).comp (pullRel P f hf) = (res P (pullLast f hf)).comp (T.edge P) := by
  rw [edge, Cx.Hom.comp_assoc, exc_pullRel]
  rfl

lemma abs_pullRel (f : C(X, Y)) (hf : S.Maps T f) :
    (S.abs P).comp (pullRel P f hf) = (res P f).comp (T.abs P) := rfl

lemma seamBoundary_pullRel {S : Shell (r+1) X} {T : Shell (r+1) Y}
    (f : C(X, Y)) (hf : S.Maps T f) (x : T.smaller.Group P) :
    S.seamBoundary P ((pullRel P (pullSeam f hf) hf.smaller).H r x) =
      (pullPart P f hf).H ((r+1 : ℕ) : ℤ) (T.seamBoundary P x) := by
  simp only [seamBoundary, AddMonoidHom.comp_apply]
  erw [Hsq (abs_pullRel ..), pullPart, ← fiber.naturality]

variable {P}

theorem IsClass.pullRel {a : Seed P}
    (f : C(X, Y)) (hf : S.Maps T f)
    {x : T.Group P} (h : T.IsClass P a x) :
    S.IsClass P a ((pullRel P f hf).H r x) := by
  induction r generalizing X Y with
  | zero =>
    rw [isClass_zero] at h ⊢
    refine (Hsq (i := 0) (edge_pullRel P f hf) x).trans ?_
    rw [h, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← res_comp]
  | succ r ih =>
    rw [isClass_succ] at h ⊢
    obtain ⟨y, hy, he⟩ := h
    exact ⟨_, ih (pullSeam f hf) hf.smaller hy,
      by rw [Hsq (exc_pullRel ..), he, seamBoundary_pullRel]⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Shell

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Shell
open Cx (NatX)

variable {ι : Type}

/-- A shell on the origin term of a cube, suitable for marking a class. -/
@[ext] structure CubeShell (r : ℕ) (D : Cube ι ⥤ TopCat.{0}) where
  shell : Shell r (D.obj Cube.empty)
  bound (i : ι) (x : D.obj (Cube.one i)) :
    D.map (Cube.stop (Cube.one i)) x ∈ shell.front

namespace CubeShell

variable {r : ℕ} {D E : Cube ι ⥤ TopCat.{0}}
variable (S : CubeShell r D) (T : CubeShell r E)

def j : TopCat.of S.shell.front ⟶ D.obj Cube.empty :=
  TopCat.ofHom S.shell.incFront

lemma factors : Cube.Factors D S.j := by
  intro i
  let u := D.map (Cube.stop (.one i))
  let f : D.obj (.one i) ⟶ TopCat.of S.shell.front :=
    TopCat.ofHom ⟨fun x => ⟨u x, S.bound i x⟩, u.hom.continuous.subtype_mk _⟩
  exact ⟨f, rfl⟩

instance : Mono S.j := by
  constructor
  intro X f g h
  ext x
  exact congrArg (fun v => v.hom x) h

variable [LinearOrder ι] [Fintype ι]

def pairMap : Cube.cell D ⟶ Cell.pair S.j :=
  Cube.toPair D S.j S.factors

variable (P : Theory)

abbrev cochains (D : Cube ι ⥤ TopCat.{0}) :=
  (Cube.baseCell ι).coh (D.op ⋙ P)

def includePair : (Cell.pair S.j).coh P ⟶ₖ cochains P D :=
  ((Cube.baseCell ι).cohMapIso D P).hom.comp (Cell.pull P S.pairMap)

/-- Shell class on a cubical cell. -/
def IsMark (a : Seed P) (x : (cochains P D).H r) : Prop :=
  ∃ y : ((Cell.pair S.j).coh P).H r,
    S.shell.IsClass P a ((Cell.cohPairIso P S.j).hom.H r y) ∧
    (S.includePair P).H r y = x

variable {P}

theorem existsUnique_mark {R} (e : Excisive P R) (a : Seed P)
    (h : S.shell.Regular R) :
    ∃! x, S.IsMark P a x := by
  have u := S.shell.existsUnique_class e a h
  let b := Cx.isoHEquiv (Cell.cohPairIso P S.j) r
  obtain ⟨x, hx⟩ := u.exists
  obtain ⟨y, rfl⟩ := b.surjective x
  refine ⟨_, ⟨y, hx, rfl⟩, ?_⟩
  rintro _ ⟨y', hy', rfl⟩
  have : y' = y := b.injective (u.unique hy' hx)
  rw [this]

variable {S T}

theorem IsMark.post {Q : Theory} (u : NatX P Q)
    {a : Seed P} {b : Seed Q} (hab : (atSpace u Unit).H 0 a = b)
    {x} (h : S.IsMark P a x) :
    S.IsMark Q b (((Cube.baseCell ι).cohNat (u.whisker D.op)).H r x) := by
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨((Cell.pair S.j).cohNat u).H r y, ?_, ?_⟩
  · rw [Hsq (Cell.cohPairIso_nat ..)]
    exact hy.post u hab
  · apply Hsq
    rw [includePair, Cx.Hom.comp_assoc, Cell.cohNat_naturality]
    rfl

variable (P S T)

abbrev pull (f : D ⟶ E) : cochains P E ⟶ₖ cochains P D :=
  (Cube.baseCell ι).cohTrans (Functor.whiskerRight (NatTrans.op f) P)

lemma includePair_natural (f : D ⟶ E)
    (v : TopCat.of S.shell.front ⟶ TopCat.of T.shell.front)
    (w : v ≫ T.j = S.j ≫ f.app Cube.empty) :
    (S.includePair P).comp (Cell.pull P (Cell.pairMap _ _ _ _ w)) =
      (pull P f).comp (T.includePair P) := by
  have sq :
      Cx.Hom.comp (Cell.pull P S.pairMap) (Cell.pull P (Cell.pairMap _ _ _ _ w)) =
        Cx.Hom.comp (Cell.pull P (Cube.cellMap f)) (Cell.pull P T.pairMap) :=
    ((Cell.pull_comp ..).symm.trans (congrArg (Cell.pull P)
      (Cube.toPair_nat _ _ _ _ f v w).symm)).trans (Cell.pull_comp ..)
  have sq' :
      Cx.Hom.comp ((Cube.baseCell ι).cohMapIso D P).hom (Cell.pull P (Cube.cellMap f)) =
        (pull P f).comp ((Cube.baseCell ι).cohMapIso E P).hom :=
    Cell.cohMapIso_trans ..
  rw [includePair, Cx.Hom.comp_assoc, sq, ← Cx.Hom.comp_assoc, sq']
  rfl

variable {P S T}

theorem IsMark.pull (f : D ⟶ E)
    (hf : S.shell.Maps T.shell (f.app Cube.empty).hom)
    {a : Seed P} {x} (h : T.IsMark P a x) :
    S.IsMark P a ((pull P f).H r x) := by
  let v : TopCat.of S.shell.front ⟶ TopCat.of T.shell.front :=
    TopCat.ofHom (pullFront _ hf)
  have w : v ≫ T.j = S.j ≫ f.app Cube.empty := rfl
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨(Cell.pull P (Cell.pairMap _ _ _ _ w)).H r y, ?_,
    Hsq (includePair_natural _ _ _ f v w) y⟩
  rw [Hsq (Cell.cohPairIso_naturality ..)]
  exact hy.pullRel _ hf

end CubeShell
end OAI.NumberTheory.Transcendence.MumfordTate.M
