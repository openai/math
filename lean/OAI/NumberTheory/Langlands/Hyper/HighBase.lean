module

public import OAI.NumberTheory.Langlands.Hyper.HyperSplit

/-!
# Splitting via column disjointness: interface (Type 1) Same proof with larger spaces for
base and probe families, still fitting in Type 1.
-/

@[expose] public section

noncomputable section

/-! ## From Tower -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {A : Type 1} [Ring A] [Algebra k A]

namespace Attach

variable {a : DGA k A} {B U V : Type*} [Ring B] [Algebra k B] {b : DGA k B}
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  {g : Grade k U} {h : Grade k V} (r : Attach a g)

abbrev pre₁ (u : V →ₗ[k] U) (hu : h.Degree g 0 u) : Attach a h where
  d := r.d ∘ₗ u
  degree := r.degree.comp hu
  closed _ := r.closed _

variable [CharZero k] (s : Attach b h) (f : a.Hom b)
  (v : U →ₗ[k] V) (hv : g.Degree h 0 v) (dv : ∀ x, s.d (v x) = f (r.d x))

include dv in
def map₁ : r.dga.Hom s.dga :=
  r.lift (s.embedding.comp f) (Free.gen _ _ ∘ₗ v)
    ((Free.degree_gen _ _).comp hv)
    (fun x => (s.d_gen _).trans (congrArg (Free.base _ _) (dv x)))

lemma map₁_base (x) :
    r.map₁ s f v hv dv (Free.base _ _ x) = Free.base _ _ (f x) := r.lift_base ..

lemma map₁_gen (x) :
    r.map₁ s f v hv dv (Free.gen _ _ x) = Free.gen _ _ (v x) := r.lift_gen ..

end Attach

/-- Presheaf of free extensions of a DGA.
Allow a nontrivial action on the base, e.g. when descending. -/
structure Tower₁ (a : DGA k A) (C : Type 1) [SmallCategory C] where
  gen : Generators k C
  rel (X) : Attach a (gen.gr X)
  move {X Y : C} (u : X ⟶ Y) : a.Hom a
  move_id (X : C) (x) : move (𝟙 X) x = x
  move_comp {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) (x) :
    move (u ≫ v) x = move u (move v x)
  compatible {X Y : C} (u : X ⟶ Y) (x) :
    (rel X).d (gen.res u x) = move u ((rel Y).d x)

namespace Tower₁

variable [CharZero k] {a : DGA k A} (s : Tower₁ a C)

abbrev res {X Y : C} (u : X ⟶ Y) : (s.rel Y).dga.Hom (s.rel X).dga :=
  (s.rel Y).map₁ _ (s.move u) (s.gen.res u) (s.gen.degree u) (s.compatible u)

abbrev V : CDGA k C where
  obj X := (s.rel X).ExtAlg
  str X := (s.rel X).dga
  res := s.res
  res_id X x := by
    induction x using Free.induction a.toSigned (s.gen.gr X) with
    | base => rw [Attach.map₁_base,move_id]
    | gen => rw [Attach.map₁_gen,Sys.res_id]; rfl
    | add _ _ hx hy => rw [map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,hx,hy]
  res_comp {X Y Z} u v x := by
    induction x using Free.induction a.toSigned (s.gen.gr Z) with
    | base => rw [Attach.map₁_base,Attach.map₁_base,Attach.map₁_base,move_comp]
    | gen => rw [Attach.map₁_gen,Attach.map₁_gen,Attach.map₁_gen,Sys.res_comp]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]

lemma res_base {X Y : C} (u : X ⟶ Y) (x) :
    s.V.res u (Free.base _ _ x) = Free.base _ _ (s.move u x) :=
  Attach.map₁_base _ _ _ _ (s.gen.degree u) (s.compatible u) x

lemma res_gen {X Y : C} (u : X ⟶ Y) (x) :
    s.V.res u (Free.gen _ _ x) = Free.gen _ _ (s.gen.res u x) :=
  Attach.map₁_gen _ _ _ _ (s.gen.degree u) (s.compatible u) x

end Tower₁

variable {Q : Type 1} [AddCommGroup Q] [Module k Q] {a : DGA k A} {g : Grade k Q}

/-- A graded generator presheaf mapping to the graded space Q. Extension differential
is routed via this map according to the rule `r`. -/
structure Labelled₁ (C : Type 1) [SmallCategory C] (_r : Attach a g) where
  gen : Generators k C
  q (X) : gen.obj X →ₗ[k] Q
  degree (X) : (gen.gr X).Degree g 0 (q X)
  natural {X Y : C} (u : X ⟶ Y) (x) : q X (gen.res u x) = q Y x

namespace Labelled₁

variable {r : Attach a g} (E : Labelled₁ C r)

abbrev tower : Tower₁ a C where
  gen := E.gen
  rel X := r.pre₁ _ (E.degree X)
  move _ := .id _
  move_id _ _ := rfl
  move_comp _ _ _ := rfl
  compatible u x := congrArg r.d (E.natural u x)

/-- Candidate weight kernel. -/
structure Kernel (_E : Labelled₁ C r) where
  K : Submodule k Q
  stable : ∀ t, ∀ x ∈ K, g.scale t x ∈ K

variable [CharZero k]

abbrev V := E.tower.V

def base : Section a E.V where
  app X := (E.tower.rel X).embedding
  natural u x := E.tower.res_base u x

namespace Kernel

variable {E} (S : E.Kernel)

abbrev gr := g.sub S.K S.stable

abbrev rel : Attach a S.gr :=
  r.pre₁ S.K.subtype (Grade.degree_zero_iff.mpr fun _ _ => rfl)

structure Lift where
  y (X) : S.K →ₗ[k] E.gen.obj X
  degree (X) : S.gr.Degree (E.gen.gr X) 0 (y X)
  natural {X Y} (u : X ⟶ Y) (x) : E.gen.res u (y Y x) = y X x
  over (X x) : E.q X (y X x) = x.val

namespace Lift

variable {S} (L : S.Lift)

def map (X) : S.rel.dga.Hom (E.V.str X) :=
  S.rel.map₁ (E.tower.rel X) (.id _) (L.y X) (L.degree X)
    (fun x => congrArg r.d (L.over X x))

lemma map_base (X x) : L.map X (Free.base _ _ x) = Free.base _ _ x := by
  erw [map,Attach.map₁_base]; rfl
lemma map_gen (X x) : L.map X (Free.gen _ _ x) = Free.gen _ _ (L.y X x) := by
  erw [map,Attach.map₁_gen]

def sec : Section S.rel.dga E.V where
  app := L.map
  natural u x := by
    induction x using Free.induction a.toSigned S.gr with
    | base => rw [map_base,E.tower.res_base,map_base]; rfl
    | gen => rw [map_gen,E.tower.res_gen,map_gen,L.natural]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]

end Lift
end Kernel
end Labelled₁
end OAI.NumberTheory.Langlands.Hyper

/-! ## From Mark -/

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] [CharZero k]
  {A : Type 1} [Ring A] [Algebra k A]
  {U Q : Type*} [AddCommGroup U] [Module k U] [AddCommGroup Q] [Module k Q]

namespace Attach

variable {a : DGA k A} {g : Grade k Q} {h : Grade k U} {r : Attach a g}

/-- In particular, take scaling by a unit according to an extra grading (generator
grade prescribed as a function of cohomological degree). -/
structure Mark₁ (r : Attach a g) where
  c : ℤ → k
  f : a.Hom a
  eq : ∀ x, r.d (g.mark c x) = f (r.d x)

namespace Mark₁

variable (m : r.Mark₁)

def act : r.dga.Hom r.dga :=
  r.map₁ _ m.f _ (g.degree_mark m.c) m.eq

lemma act_base (x) : m.act (Free.base _ _ x) = Free.base _ _ (m.f x) :=
  map₁_base _ _ _ _ _ m.eq _

lemma act_gen (x) : m.act (Free.gen _ _ x) = Free.gen _ _ (g.mark m.c x) :=
  map₁_gen _ _ _ _ _ m.eq _

abbrev pre (u : U →ₗ[k] Q) (hu : h.Degree g 0 u) : (r.pre₁ u hu).Mark₁ where
  c := m.c
  f := m.f
  eq x := by
    change r.d (u _) = _
    rw [← hu.mark,m.eq]; rfl

end Mark₁
end Attach

namespace Labelled₁

open CategoryTheory

variable {C : Type 1} [SmallCategory C]
  {P : Type 1} [AddCommGroup P] [Module k P]
  {a : DGA k A} {g : Grade k P} {r : Attach a g} (E : Labelled₁ C r) (m : r.Mark₁)

abbrev mark (X) : (E.tower.rel X).Mark₁ := m.pre _ (E.degree X)

def act : E.V.Hom E.V where
  app X := (E.mark m X).act
  natural {X Y} u x := by
    induction x using Free.induction a.toSigned (E.gen.gr Y) with
    | base =>
      rw [E.tower.res_base, Attach.Mark₁.act_base, Attach.Mark₁.act_base,E.tower.res_base]
      rfl
    | gen =>
      rw [E.tower.res_gen, Attach.Mark₁.act_gen, Attach.Mark₁.act_gen,E.tower.res_gen]
      rw [(E.gen.degree u).mark]
    | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]

lemma act_base (X x) : (E.act m).app X (Free.base _ _ x) = Free.base _ _ (m.f x) :=
  (E.mark m X).act_base x

lemma act_gen (X x) :
    (E.act m).app X (Free.gen _ _ x) = Free.gen _ _ ((E.gen.gr X).mark m.c x) :=
  (E.mark m X).act_gen x

namespace Kernel

variable {E}

abbrev markK (S : E.Kernel) (m : r.Mark₁) : S.rel.Mark₁ :=
  m.pre S.K.subtype _

end Kernel
end Labelled₁
end OAI.NumberTheory.Langlands.Hyper

/-! ## From Split -/

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k]

open CategoryTheory

variable {C : Type 1} [SmallCategory C]
  {A : Type 1} [Ring A] [Algebra k A]
  {P : Type 1} [AddCommGroup P] [Module k P]
  {J : GrothendieckTopology C}
  {a : DGA k A} {g : Grade k P} {r : Attach a g} {E : Labelled₁ C r}

namespace Labelled₁.Kernel

/-- Disjointness detects whether a label belongs to K. -/
def Detected (S : E.Kernel) (J : GrothendieckTopology C) : Prop :=
  ∃ (D : Columns J) (M : Perp D E.gen.toSys),
    ∀ i x, M.rel i x x → E.q (D.X i) x ∈ S.K

variable [CharZero k]

/-- A splitting, simultaneously for every choice of global lifts. -/
structure Splitting (S : E.Kernel) (J : GrothendieckTopology C) where
  p : (RingH.signed J E.V).Hom S.rel.dga.coh
  base (x) : p (E.base.onCoh J x) = S.rel.embedding.onCoh x
  left_inverse (L : S.Lift) (x) : p (L.sec.onCoh J x) = x
  acts (m : r.Mark₁) (x) :
    p (RingH.post (E.act m) x) = (S.markK m).act.onCoh (p x)

end Labelled₁.Kernel

end OAI.NumberTheory.Langlands.Hyper

/-! ## From Fruit -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k]
  {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}

/- Equivariance of inclusion as well. -/

namespace Labelled₁.Kernel.Lift

variable
  {A : Type 1} [Ring A] [Algebra k A]
  {Q : Type 1} [AddCommGroup Q] [Module k Q]
  {a : DGA k A} {g : Grade k Q} {r : Attach a g} {E : Labelled₁ C r}
  {S : E.Kernel} (l : S.Lift)

lemma acts (m : r.Mark₁) (X x) :
    (E.act m).app X (l.map X x) = l.map X ((S.markK m).act x) := by
  induction x using Free.induction a.toSigned S.gr with
  | base =>
    rw [map_base,E.act_base,Attach.Mark₁.act_base,map_base]
  | gen =>
    rw [map_gen,E.act_gen,Attach.Mark₁.act_gen,map_gen,(l.degree X).mark]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | mul _ _ hx hy => simp only [map_mul,hx,hy]

lemma acts_onCoh (m : r.Mark₁) (x) :
    RingH.post (E.act m) (l.sec.onCoh J x) =
      l.sec.onCoh J ((S.markK m).act.onCoh x) := by
  obtain ⟨x,rfl⟩ := S.rel.dga.surj_q x
  induction x using S.rel.dga.Z.induction with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | homog i x hx =>
    rw [DGA.Hom.onCoh_q]
    exact ((l.sec.rep_q J (S.rel.dga.homog_Z.mp hx)).post _).eq
      (l.sec.rep_q J (S.rel.dga.homog_Z.mp ((S.markK m).act.onZ.homog hx)))
      (fun X => l.acts m _ _)

end Labelled₁.Kernel.Lift

end OAI.NumberTheory.Langlands.Hyper
