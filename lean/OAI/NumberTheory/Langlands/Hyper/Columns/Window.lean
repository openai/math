module

public import OAI.NumberTheory.Langlands.Hyper.Columns
public import OAI.NumberTheory.Langlands.Hyper.Unit
public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Stalks for column points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}

namespace Columns

/-- Nonempty column set. -/
abbrev Window := {s : Set ℕ // s.Nonempty}

def total : Window := ⟨Set.univ, Set.univ_nonempty⟩

variable (D : Columns J)

/-- Subsystem indexing the stalk. -/
structure Near (w : Window) where
  i : D.I
  ok : D.col i ⊆ w.1

variable (L : Sys k C) (w : Window)

instance : Preorder (D.Near w) := Preorder.lift Near.i

instance : Nonempty (D.Near w) :=
  let ⟨i,h⟩ := D.exists_col _ w.prop
  ⟨⟨i,h.le⟩⟩

instance : IsDirectedOrder (D.Near w) where
  directed a b :=
    let ⟨i,ha,hb,hi⟩ := D.common _ w.prop _ _ a.ok b.ok
    ⟨⟨i,hi.le⟩,ha,hb⟩


abbrev sections (i : D.Near w) := L.obj (D.X i.i)

def step (i j : D.Near w) (h : i ≤ j) : D.sections L w i →ₗ[k] D.sections L w j :=
  L.res (D.edge h)

instance : DirectedSystem (D.sections L w) (D.step L w · · ·) where
  map_self _ _ := by rw [step,edge_id,Sys.res_id]; rfl
  map_map _ _ _ h e _ := by rw [step,step,step,D.edge_trans h e,Sys.res_comp]

def Stalk := DirectLimit (D.sections L w) (D.step L w)
deriving AddCommGroup, Module k

def germ (i : D.Near w) : L.obj (D.X i.i) →ₗ[k] D.Stalk L w :=
  DirectLimit.Module.of k _ (D.sections L w) (D.step L w) i

lemma germ_res {i j : D.Near w} (h : i ≤ j) (x) :
    D.germ L w j (L.res (D.edge h) x) = D.germ L w i x :=
  DirectLimit.Module.of_f (f := D.step L w) (hij := h)

lemma represented (x : D.Stalk L w) : ∃ i y, D.germ L w i y = x :=
  Quotient.inductionOn x (fun z => ⟨z.1,z.2,rfl⟩)

lemma germ_zero (i) (x) : D.germ L w i x = 0 ↔ ∃ j, ∃ h : i ≤ j, L.res (D.edge h) x = 0 :=
  DirectLimit.exists_eq_zero (G := D.sections L w) (f := D.step L w) ⟨i,x⟩

variable {A : Type*} [AddCommGroup A] [Module k A]

def descend (f : ∀ i : D.Near w, L.obj (D.X i.i) →ₗ[k] A)
    (h : ∀ i j (e : i ≤ j) x, f j (L.res (D.edge e) x) = f i x) :
    D.Stalk L w →ₗ[k] A :=
  DirectLimit.Module.lift k _ (D.sections L w) (D.step L w) f h

lemma descend_germ (f : ∀ i : D.Near w, L.obj (D.X i.i) →ₗ[k] A) (h) (i x) :
    D.descend L w f h (D.germ L w i x) = f i x := rfl

lemma loc (i : D.Near w) {P : ∀ ⦃Y⦄, (Y ⟶ D.X i.i) → Prop} (h : Loc J P) :
    ∃ j, ∃ e : i ≤ j, P (D.edge e) := by
  obtain ⟨S,hS,hp⟩ := h
  obtain ⟨j,hij,c,hj⟩ := D.cover _ S hS
  exact ⟨⟨j,c.le.trans i.ok⟩,hij,hp _ hj⟩

variable {w} {v : Window}

abbrev widen (e : w ≤ v) (i : D.Near w) : D.Near v := ⟨i.i,i.ok.trans e⟩

def change (e : w ≤ v) : D.Stalk L w →ₗ[k] D.Stalk L v :=
  D.descend L w (fun i => D.germ L v (D.widen e i)) (fun i j h =>
    D.germ_res L v (show D.widen e i ≤ D.widen e j from h))

lemma change_germ (e : w ≤ v) (i x) :
    D.change L e (D.germ L w i x) = D.germ L v (D.widen e i) x := rfl

variable (U : Coeff k C)

def scale (w : Window) (t : kˣ) : D.Stalk U.toSys w →ₗ[k] D.Stalk U.toSys w :=
  D.descend U.toSys w (fun i => D.germ U.toSys w i ∘ₗ (U.dg _).scale t)
    (fun _ _ e _ => by rw [LinearMap.comp_apply,(U.degree_res _).eq,D.germ_res _ _ e]; rfl)

lemma scale_germ (t) (i : D.Near w) (x) :
    D.scale U w t (D.germ U.toSys w i x) = D.germ U.toSys w i ((U.dg _).scale t x) := rfl

def diff (w : Window) : D.Stalk U.toSys w →ₗ[k] D.Stalk U.toSys w :=
  D.descend U.toSys w (fun i => D.germ U.toSys w i ∘ₗ (U.dg _).d)
    (fun _ _ e _ => by rw [LinearMap.comp_apply,U.d_res,D.germ_res _ _ e]; rfl)

lemma diff_germ (i : D.Near w) (x) :
    D.diff U w (D.germ U.toSys w i x) = D.germ U.toSys w i ((U.dg _).d x) := rfl

def gr (w : Window) : Grade k (D.Stalk U.toSys w) where
  scale := D.scale U w
  spanning P hom add x := by
    obtain ⟨i,x,rfl⟩ := D.represented _ _ x
    induction x using (U.gr _).induction with
    | homog m x hx => exact hom m _ fun t => by rw [scale_germ,hx,map_smul]
    | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

abbrev dg (w : Window) : DG k (D.Stalk U.toSys w) where
  toGrade := D.gr U w
  d := D.diff U w
  degree_d t x := by
    obtain ⟨i,x,rfl⟩ := D.represented _ _ x
    change D.scale U w t _ = _ • D.diff U w (D.scale U w t _)
    rw [diff_germ,scale_germ,scale_germ,diff_germ,(U.dg _).degree_d,map_smul]
  dd x := by
    obtain ⟨i,x,rfl⟩ := D.represented _ _ x
    rw [diff_germ,diff_germ,DG.dd,map_zero]

variable {B : Type 1} [SmallCategory B]

structure Frame (B : Type 1) [SmallCategory B] where
  w : B → Window
  incl {p q : B} (u : p ⟶ q) : w q ≤ w p

variable (F : Frame B)

abbrev spaces (U : Coeff k C) : Coeff k B where
  obj p := D.Stalk U.toSys (F.w p)
  res u := D.change U.toSys (F.incl u)
  res_id _ := LinearMap.ext fun x => by obtain ⟨_,_,rfl⟩ := D.represented _ _ x; rfl
  res_comp _ _ x := by obtain ⟨_,_,rfl⟩ := D.represented _ _ x; rfl
  dg p := D.dg U (F.w p)
  degree_res _ := Grade.degree_zero_iff.mpr fun _ x => by
    obtain ⟨_,_,rfl⟩ := D.represented _ _ x; rfl
  d_res _ x := by obtain ⟨_,_,rfl⟩ := D.represented _ _ x; rfl

variable {U} {W : Coeff k B} {m : ℤ}

/-- Give the map on each stage. -/
def descendCycle (f : ∀ p, ∀ i : D.Near (F.w p), U.obj (D.X i.i) →ₗ[k] W.obj p)
    (h : ∀ p i j (e : i ≤ j) x, f p j (U.res (D.edge e) x) = f p i x)
    (nat : ∀ {p q} (u : p ⟶ q) i x, W.res u (f q i x) = f p (D.widen (F.incl u) i) x)
    (degree : ∀ p i, (U.gr _).Degree (W.gr p) m (f p i))
    (comm : ∀ p i x, (W.dg p).d (f p i x) = f p i ((U.dg _).d x)) :
    Cycle (D.spaces F U) W m :=
  .mk (fun p => D.descend _ _ _ (h p))
    (fun u x => by obtain ⟨i,x,rfl⟩ := D.represented _ _ x; exact nat u i x)
    (fun p t x => by obtain ⟨i,x,rfl⟩ := D.represented _ _ x; exact degree p i t x)
    (fun p x => by obtain ⟨i,x,rfl⟩ := D.represented _ _ x; exact comm p i x)

variable (R : Res J (scalars k C))

def augment : Cycle (D.spaces F R.toCoeff) ((scalars k B).single 0) 0 :=
  D.descendCycle F (fun _ _ => R.ε.app _)
    (fun _ _ _ _ _ => R.ε_res ..) (fun _ _ _ => rfl)
    (fun _ _ => R.ε.degree _) (fun _ _ => R.ε.comm _)

lemma stalk_surj (p) (x) :
    ∃ y, D.diff R.toCoeff (F.w p) y = 0 ∧ (D.augment F R).app p y = x := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (D.Near (F.w p)))
  obtain ⟨j,_,y,dy,ey⟩ := D.loc _ i (R.surj x)
  exact ⟨D.germ R.toSys _ j y, by rw [diff_germ,dy,map_zero],ey⟩

lemma stalk_acyclic (p) (x) (dx : D.diff R.toCoeff (F.w p) x = 0)
    (ex : (D.augment F R).app p x = 0) :
    ∃ y, D.diff R.toCoeff (F.w p) y = x := by
  obtain ⟨i,x,rfl⟩ := D.represented _ _ x
  change R.ε.app (D.X i.i) x = 0 at ex
  rw [diff_germ,germ_zero] at dx
  obtain ⟨j,h,d⟩ := dx
  rw [← R.d_res] at d
  obtain ⟨l,e,y,dy⟩ := D.loc _ j (R.acyclic _ d (by rw [R.ε_res,ex,map_zero]))
  refine ⟨D.germ R.toSys _ l y, ?_⟩
  rw [diff_germ,dy,D.germ_res _ _ e,D.germ_res _ _ h]

/-- Resolution on the stalk diagram. -/
abbrev project : Res ⊥ (scalars k B) where
  toCoeff := D.spaces F R.toCoeff
  ε := D.augment F R
  surj _ := .all fun p _ => D.stalk_surj F R p _
  acyclic {p} x dx ex := by
    obtain ⟨y,dy⟩ := D.stalk_acyclic F R _ x dx ex
    exact .all fun _ u => ⟨_, ((D.spaces F R.toCoeff).d_res u y).trans (congrArg _ dy)⟩

variable {R} {S : Res J (scalars k C)}

def refine (a : R.Map S) : (D.project F R).Map (D.project F S) where
  hom := D.descendCycle F (fun _ i => D.germ S.toSys _ i ∘ₗ a.hom.app _)
    (fun _ _ _ e _ => by rw [LinearMap.comp_apply,← a.hom.natural,D.germ_res _ _ e]; rfl)
    (fun _ _ _ => rfl) (fun p i => Grade.degree_zero_iff.mpr fun t x =>
      congrArg (D.germ S.toSys _ i) ((a.hom.degree _).eq t x))
    (fun _ i x => congrArg (D.germ S.toSys _ i) (a.hom.comm _ x))
  over _ x := by obtain ⟨_,x,rfl⟩ := D.represented _ _ x; exact a.over _ x

end Columns
end OAI.NumberTheory.Langlands.Hyper
