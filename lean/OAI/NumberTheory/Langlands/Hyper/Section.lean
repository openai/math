module

public import OAI.NumberTheory.Langlands.Hyper.Coh
public import OAI.NumberTheory.Langlands.Hyper.CupMap
public import OAI.NumberTheory.Langlands.Hyper.Grade.Assemble
import OAI.NumberTheory.Langlands.Hyper.Acyclic

/-!
# Maps from algebras of sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {L : Sys k C}
  {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {V W : CDGA k C}

namespace RingH

/-- A class represented by a family of sections. -/
def Rep (x : RingH J V) (m : ℤ) (y : ∀ X, V.obj X) : Prop :=
  ∃ f : Cycle ((scalars k C).single 0) V.coeff m, ofH (H.cls J f) = x ∧
    ∀ X, f.app X (.up 1) = y X

namespace Rep

variable {x x' : RingH J V} {m m' : ℤ} {y y' : ∀ X, V.obj X}

lemma eq (h : Rep x m y) (h' : Rep x' m y') (e : ∀ X, y X = y' X) : x = x' :=
  let ⟨_,hf,ef⟩ := h
  let ⟨_,hg,eg⟩ := h'
  by rw [← hf, ← hg, Cycle.scalars_ext
    (fun X => (ef X).trans ((e X).trans (eg X).symm))]

lemma eq_zero (h : Rep x m y) (z : ∀ X, V.obj X)
    (nat : ∀ {X Y} (u : X ⟶ Y), V.res u (z Y) = z X)
    (gr : ∀ X, (V.str X).Homog (m-1) (z X))
    (d : ∀ X, (V.str X).d (z X) = y X) : x = 0 := by
  obtain ⟨f,rfl,hf⟩ := h
  suffices H.cls J f = 0 by rw [this,map_zero]

  rw [H.cls]
  refine Cycle.Null.roof_zero ⟨fun X => ULift.moduleEquiv.toLinearMap.smulRight (z X),
    ⟨?_, ?_⟩, ?_⟩
  · intro X Y u a
    change V.res u (a.down • z Y) = a.down • z X
    rw [map_smul,nat]
  · intro X t a
    change (V.str X).scale t (a.down • z X) =
      (t:k)^(m-1) • (((t:k) ^ (0:ℤ) • a.down) • z X)
    rw [zpow_zero,one_smul,map_smul,gr,smul_comm]
  · intro X a
    change f.app X a = (V.str X).d (a.down • z X) + (0:k) • z X
    rw [f.app_scalars X a,hf,map_smul,d,zero_smul,add_zero]

variable [CharZero k]

lemma homog (h : Rep x m y) : (signed J V).Homog m x :=
  let ⟨_,hx,_⟩ := h
  hx ▸ homog_roof (.trivial J _) _

lemma one : Rep (1 : RingH J V) 0 (fun _ => 1) :=
  ⟨V.one,rfl,V.one_app⟩

lemma mul_eq (h : Rep x m y) (h' : Rep x' m' y')
    {z w} (hz : Rep z (m+m') w) (e : ∀ X, y X * y' X = w X) :
    x * x' = (z : RingH J V) := by
  obtain ⟨f,rfl,hf⟩ := h
  obtain ⟨g,rfl,hg⟩ := h'
  obtain ⟨l,rfl,hl⟩ := hz
  rw [← ofH_cup]
  refine congrArg ofH (CDGA.cup_cls f g l rfl ?_)
  intro X a
  rw [l.app_scalars X a,f.app_scalars X a,hl,hf,hg,smul_mul_assoc,e]

lemma post (p : V.Hom W) (h : Rep x m y) :
    Rep (post p x) m (fun X => p.app X (y X)) := by
  obtain ⟨f,rfl,hf⟩ := h
  rw [post_ofH,H.post_cls]
  refine ⟨(p.cycle.comp f).cast (zero_add _),congrArg ofH (H.roof_cast ..),fun X => ?_⟩
  rw [Cycle.cast_app,Cycle.comp_app,LinearMap.comp_apply,hf]
  rfl

lemma pull {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}
    (p : Lifts F K J) (h : Rep x m y) :
    Rep (pull p x) m (fun X => y (F.obj X)) := by
  obtain ⟨f,rfl,hf⟩ := h
  rw [pull_ofH,H.pull_cls]
  exact ⟨f.pull F, rfl, fun X => hf _⟩

end Rep

end RingH

/-- Algebra of sections. -/
structure Section (a : DGA k A) (V : CDGA k C) where
  app : ∀ X, a.Hom (V.str X)
  natural {X Y} (u : X ⟶ Y) (x) : V.res u (app Y x) = app X x

namespace Section

variable [CharZero k]

section Zero

variable {a : Signed k A} (s : Section a.dga V) (J)

def cycle (m) : a.piece m →ₗ[k] Cycle ((scalars k C).single 0) V.coeff m where
  toFun x := Cycle.ofGlobal (fun X => s.app X x)
    (fun u => s.natural u _) (fun X => (s.app X).homog x.property)
    (fun X => ((s.app X).commute _).trans (map_zero _))
  map_add' x y := Cycle.ext fun X t => by
    change t.down • s.app X ((x:A) + y) = _
    rw [map_add,smul_add]; rfl
  map_smul' r x := Cycle.ext fun X t => by
    change t.down • s.app X (r • (x:A)) = _
    rw [map_smul,smul_comm]; rfl

def clsLinear : A →ₗ[k] RingH J V :=
  a.assemble fun m => RingH.ofH.toLinearMap ∘ₗ H.cls J ∘ₗ s.cycle m

lemma repLinear {m x} (hx : a.Homog m x) :
    RingH.Rep (s.clsLinear J x) m (fun X => s.app X x) := by
  rw [clsLinear,hx.assemble]
  exact ⟨s.cycle m ⟨x,hx⟩, rfl, fun X => one_smul k _⟩

/-- Classes of sections (zero differential source). -/
def cls : a.Hom (RingH.signed J V) where
  toAlgHom := AlgHom.ofLinearMap (s.clsLinear J)
    ((s.repLinear J a.homog_one).eq .one (fun X => map_one _)) (by
      intro x y
      induction x using a.induction with
      | add _ _ hx hy => rw [add_mul,map_add,map_add,hx,hy,add_mul]
      | homog _ _ hx =>
        induction y using a.induction with
        | add _ _ hx hy => rw [mul_add,map_add,map_add,hx,hy,mul_add]
        | homog _ _ hy =>
          exact ((s.repLinear J hx).mul_eq (s.repLinear J hy)
            (s.repLinear J (a.homog_mul hx hy)) (fun X => (map_mul (s.app X) ..).symm)).symm)
  degree := Grade.degree_of_homog fun _ _ hx => by
    rw [add_zero]; exact (s.repLinear J hx).homog

lemma rep {m x} (hx : a.Homog m x) :
    RingH.Rep (s.cls J x) m (fun X => s.app X x) := s.repLinear J hx

end Zero

variable {a : DGA k A} (s : Section a V) (J)

def closed : Section a.Z.dga V where
  app X :=
    { toHom := (s.app X).toHom.comp a.incl
      commute' x := by
        change (V.str X).d (s.app X x) = s.app X (0 : A)
        rw [(s.app X).commute,a.d_closed] }
  natural u x := s.natural u _

lemma cls_bd (x) : s.closed.cls J (a.bd x) = 0 := by
  induction x using a.induction with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | homog i x hx =>
    exact (s.closed.rep J (a.degree_bd.homog hx)).eq_zero (fun X => s.app X x)
      (fun u => s.natural u x)
      (fun X => by rw [add_sub_cancel_right]; exact (s.app X).homog hx)
      (fun X => (s.app X).commute x)

/-- Classes of sections (general source). -/
def onCoh : a.coh.Hom (RingH.signed J V) :=
  a.lift _ (s.cls_bd J)

lemma rep_q {m} {x : a.closed} (hx : a.Homog m x) :
    RingH.Rep (s.onCoh J (a.q x)) m (fun X => s.app X x) :=
  s.closed.rep J (a.homog_Z.mpr hx)

end Section
end OAI.NumberTheory.Langlands.Hyper
