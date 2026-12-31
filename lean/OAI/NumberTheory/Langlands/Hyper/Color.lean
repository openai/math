module

public import OAI.NumberTheory.Langlands.Hyper.Post
import OAI.NumberTheory.Langlands.Hyper.Truncate
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Bottom edge of hypercohomology with constant or equivariant coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}

/-- The stage isn't covered by the empty sieve. -/
def Live (J : GrothendieckTopology C) (X : C) : Prop :=
  ¬ Loc J (X := X) fun _ _ => False

lemma loc_of_dead {X : C} (h : ¬ Live J X) {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} : Loc J P :=
  (not_not.mp h).mono (fun _ _ => False.elim)

lemma Live.of {X Y : C} (u : X ⟶ Y) (h : Live J X) : Live J Y :=
  fun hy => h (hy.pull u)

lemma Live.stage {X : C} (hx : Live J X)
    {P : ∀ ⦃Y⦄, (Y ⟶ X) → Prop} (hp : Loc J P) : ∃ Y, Live J Y ∧ ∃ u : Y ⟶ X, P u := by
  by_contra! he
  exact hx (hp.bind (fun Y u hu => loc_of_dead fun hy => he Y hy u hu))

/-- A locally specified color in B, possibly twisted by injective actions. -/
structure Coloring (J : GrothendieckTopology C)
    {B : Type} (τ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → B → B) where
  color : C → B → Prop
  restrict {X Y} (u : X ⟶ Y) {b} : color Y b → color X (τ u b)
  seen (X) : Loc J (X := X) fun Y _ => ∃ b, color Y b
  unique {X b c} : Live J X → color X b → color X c → b = c

def Coloring.Solid {B τ} (d : Coloring (B := B) J τ) (b : B) : Prop :=
  ∀ ⦃X c⦄, Live J X → d.color X c → c = b

/-- Connectedness condition. -/
structure Whole (J : GrothendieckTopology C) : Prop where
  witness : ∃ X, Live J X
  plain {B : Type} (d : Coloring J (fun _ _ _ => (id : B → B))) : ∃ b, d.Solid b

variable {V : Coeff k C} {i : ℤ}
  {B G : Type} [AddCommGroup B] [Module k B] [AddCommGroup G] [Module k G]

/-- Constant or equivariant coefficients placed in degree i. -/
structure Chart (V : Coeff k C) (i : ℤ) (B : Type) [AddCommGroup B] [Module k B] where
  τ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → B → B
  inj {X Y} (u : X ⟶ Y) : Function.Injective (τ u)
  val X : B →ₗ[k] V.obj X
  natural {X Y} (u : X ⟶ Y) (b) : V.res u (val Y b) = val X (τ u b)
  bij (X) : Function.Bijective (val X)
  pure (X v) : (V.dg X).Homog i v
  zero (X v) : (V.dg X).d v = 0

namespace Chart

variable (a : Chart V i B)

/-- Description of allowed global parameters. -/
structure Settled (J : GrothendieckTopology C) (m : G →ₗ[k] B) : Prop where
  witness : ∃ X, Live J X
  inj : Function.Injective m
  fixed {X Y} (u : X ⟶ Y) (g) : a.τ u (m g) = m g
  solid (d : Coloring J a.τ) : ∃ g, d.Solid (m g)

include a in
lemma res_injective {X Y} (u : X ⟶ Y) : Function.Injective (V.res u) := by
  intro x y h
  obtain ⟨x,rfl⟩ := (a.bij Y).2 x
  obtain ⟨y,rfl⟩ := (a.bij Y).2 y
  rw [a.natural,a.natural] at h
  rw [a.inj u ((a.bij X).1 h)]

variable {R : Res J (scalars k C)} (f : Cycle R.toCoeff V i)

include a in
lemma eq_zero {X} (hx : Live J X) (x) (dx : (R.dg X).d x = 0) (ex : R.ε.app X x = 0) :
    f.app X x = 0 := by
  obtain ⟨_,_,u,y,e⟩ := hx.stage (R.acyclic x dx ex)
  apply a.res_injective u
  rw [f.natural,← e,← f.comm,a.zero,map_zero]

def coloring : Coloring J a.τ where
  color X b := ∃ x, (R.dg X).d x = 0 ∧ R.ε.app X x = .up 1 ∧ f.app X x = a.val X b
  restrict u := by
    rintro b ⟨x,dx,ex,hx⟩
    exact ⟨R.res u x, by rw [R.d_res,dx,map_zero], by rw [R.ε_res,ex]; rfl,
      by rw [← f.natural,hx,a.natural]⟩
  seen X := (R.surj (.up 1)).mono (by
    rintro Y _ ⟨x,dx,ex⟩
    obtain ⟨b,h⟩ := (a.bij Y).2 (f.app Y x)
    exact ⟨b,x,dx,ex,h.symm⟩)
  unique := by
    rintro X b c h ⟨x,dx,ex,hx⟩ ⟨y,dy,ey,hy⟩
    apply (a.bij X).1
    rw [← hx,← hy,← sub_eq_zero,← map_sub]
    exact a.eq_zero f h _ (by rw [map_sub,dx,dy,sub_self]) (by rw [map_sub,ex,ey,sub_self])

lemma color_value {b} (h : (a.coloring f).Solid b)
    {X} (hx : Live J X) (x) (dx : (R.dg X).d x = 0) :
    f.app X x = (R.ε.app X x).down • a.val X b := by
  let t := (R.ε.app X x).down
  by_cases ht : t = 0
  · rw [a.eq_zero f hx _ dx (ULift.ext _ _ ht)]
    change 0 = t • _
    rw [ht,zero_smul]
  obtain ⟨c,e⟩ := (a.bij X).2 (f.app X (t⁻¹ • x))
  have ec : c = b :=
    h hx ⟨_, by rw [map_smul,dx,smul_zero],
      by rw [map_smul]; exact ULift.ext _ _ (inv_mul_cancel₀ ht), e.symm⟩
  rw [← ec,e,map_smul,smul_inv_smul₀ ht]

end Chart

private def dead (J : GrothendieckTopology C) (V : Coeff k C) : Subcomplex V where
  s X :=
    { carrier := {x | Live J X → x = 0}
      zero_mem' := fun _ => rfl
      add_mem' := fun hx hy h => by rw [hx h,hy h,add_zero]
      smul_mem' := fun _ _ hx h => by rw [hx h,smul_zero] }
  res u _ hx h := by rw [hx (h.of u),map_zero]
  scale _ _ _ hx h := by rw [hx h,map_zero]
  d _ _ hx h := by rw [hx h,map_zero]

variable [CharZero k]

lemma H.zero_of_live {R : Res J L} (f : Cycle R.toCoeff V i)
    (h : ∀ X, Live J X → ∀ x, f.app X x = 0) :
    H.roof R f = 0 := by
  have ha : Acyclic J (dead J V).coeff := by
    intro X x _
    by_cases hx : Live J X
    · obtain rfl : x = 0 := Subtype.ext (x.prop hx)
      exact .all fun _ _ => ⟨0, by simp⟩
    · exact loc_of_dead hx
  let g := (dead J V).lift f fun X x hx => h X hx x
  have e : H.roof R f = H.post (dead J V).incl (H.roof R g) := by
    rw [H.post_roof]
    exact H.roof_congr (zero_add _).symm (fun _ _ => rfl)
  rw [e,ha.eq_zero (H.roof R g),map_zero]

namespace Chart.Settled

variable {a : Chart V i B} {m : G →ₗ[k] B} (s : a.Settled J m)

def rep : G →ₗ[k] Cycle ((scalars k C).single 0) V i where
  toFun g := Cycle.ofGlobal (fun X => a.val X (m g))
    (fun u => by rw [a.natural,s.fixed]) (fun X => a.pure _ _) (fun X => a.zero _ _)
  map_add' x y := Cycle.ext fun X t => by
    change t.down • a.val X (m (x+y)) = _
    rw [map_add,map_add,smul_add]; rfl
  map_smul' c x := Cycle.ext fun X t => by
    change t.down • a.val X (m (c • x)) = _
    rw [map_smul,map_smul,smul_comm]; rfl

omit [CharZero k] in
lemma rep_app (g X t) : (s.rep g).app X t = t.down • a.val X (m g) := rfl

def cls : G →ₗ[k] AbsH J V := H.cls J ∘ₗ s.rep

omit [CharZero k] in
lemma homog_cls (g) : (H.gr J _ _).Homog i (s.cls g) := H.homog_cls _

lemma injective_cls : Function.Injective s.cls := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  obtain ⟨X,hX⟩ := s.witness
  obtain ⟨R,v,t,_,e⟩ := (H.roof_eq_zero (.trivial J _) (s.rep g)).mp hg
  obtain ⟨Y,_,_,x,dx,ex⟩ := hX.stage (R.surj (.up 1))
  have h := e Y x
  have ex' : v.hom.app Y x = .up 1 := (v.over Y x).trans ex
  rw [Cycle.pre_app,LinearMap.comp_apply,ex',rep_app,a.zero,dx,map_zero,add_zero] at h
  exact s.inj ((a.bij Y).1 (by simpa using h))

lemma onto {x : AbsH J V} (hx : (H.gr J _ _).Homog i x) :
    ∃ g, s.cls g = x := by
  obtain ⟨R₀,f₀,rfl⟩ := H.exists_roof hx
  obtain ⟨R,hn,⟨u⟩⟩ := R₀.refine_nonpos
  rw [← H.roof_refine u]
  let f := f₀.pre u.hom
  obtain ⟨g,hg⟩ := s.solid (a.coloring f)
  refine ⟨g,?_⟩
  change H.cls J (s.rep g) = H.roof R f
  rw [H.cls_eq R,← sub_eq_zero,← map_sub]
  apply H.zero_of_live
  intro X hX x
  let p := (s.rep g).pre R.ε
  change p.app X x - f.app X x = 0
  rw [sub_eq_zero]
  induction x using (R.dg X).induction with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | homog j y hy =>
    by_cases hj : j = 0
    · subst j
      exact (a.color_value f hg hX y
        (hn ((R.dg X).degree_d.homog hy) (by decide))).symm
    · have e (q : Cycle R.toCoeff V i) : q.app X y = 0 :=
        (a.pure X _).zero_of_ne ((q.degree X).homog hy) (by omega)
      rw [e,e]

end Chart.Settled
end OAI.NumberTheory.Langlands.Hyper
