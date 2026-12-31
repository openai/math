module

public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain

/-!
# Inflation of a layer from the special variable

Structure `Reed` presents the special-fibre action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A B C : R.Alg}

structure Reed (S : Shape R) where
  level : ℕ
  Y : Space R.k
  base : Y ⟶ S.atlas level
  act : Reframe level (S.zeroInput Y)
  e : act.Equivariant (S.atlasAct _) base

/-- Map of reeds. -/
structure Reed.Map (r s : Reed S) where
  f : r.Y ⟶ s.Y
  eqv : r.act.Equivariant s.act f
  base {A : _} (x : r.Y A) :
    s.base.app (f.app x) = (S.forget eqv.le).app (r.base.app x)

abbrev Layer.reed (O : Layer S) : Reed S :=
  ⟨_,_,_,_,O.equivariant_spBase⟩

namespace Reed
variable (r : Reed S)

/-- A total point. -/
structure Wet (A : R.Alg) where
  t : R.Coord A
  x : S.atlas r.level A
  y {B : R.Alg} (φ : A ⟶ B) : R.line.map φ t = (0 : R.Coord B) → r.Y B
  over {B : R.Alg} (φ : A ⟶ B) (h : _) : r.base.app (y (B := B) φ h) = (S.atlas _).map φ x
  natural {B C : R.Alg} (φ : A ⟶ B) (ψ : B ⟶ C) (h : _) (h' : _) :
    r.Y.map ψ (y φ h) = y (φ ≫ ψ) h'

namespace Wet

variable {r}
@[ext] lemma ext {u v : r.Wet A} (et : u.t = v.t) (ex : u.x = v.x)
    (ey : ∀ {B : R.Alg} (φ : A ⟶ B) h h', u.y φ h = v.y φ h') :
    u = v := by
  cases u; cases v; cases et; cases ex; congr; funext; exact ey ..


instance : Small.{0} (r.Wet A) := by
  choose B φ h fac using R.drain (A:=A)
  let code (u : r.Wet A) : (Σ t, S.atlas r.level A × r.Y (B t)) :=
    ⟨u.t,u.x,u.y _ (h _)⟩
  have hi : Function.Injective code := by
    rintro ⟨t,x,y,e,n⟩ ⟨s,x',y',e',n'⟩ hcode
    obtain ⟨eq,eq'⟩ := Sigma.mk.inj hcode
    cases eq
    obtain ⟨eq,ey⟩ := Prod.mk.inj (eq_of_heq eq')
    refine ext rfl eq ?_
    intro C f h₁ h₂
    obtain ⟨g,rfl⟩ := fac _ _ f h₁
    exact (n _ g (h _) h₁).symm.trans ((congrArg _ ey).trans (n' _ _ _ _))
  exact small_of_injective hi

set_option backward.isDefEq.respectTransparency.types false in
def map (φ : A ⟶ B) (u : r.Wet A) : r.Wet B where
  t := R.line.map φ u.t
  x := (S.atlas _).map φ u.x
  y ψ h := u.y (φ ≫ ψ) (by rwa [Space.map_comp])
  over _ _ := by rw [u.over, Space.map_comp]
  natural _ _ _ _ := u.natural ..

lemma fit (u : r.Wet A) {q} {a : S.Actor r.level A} (ha : a.Fits q)
    (hq : Allowed u.t q) (φ : A ⟶ B) (h : R.line.map φ u.t = (0 : R.Coord B)) :
    (Actor.map φ a).Fits 0 :=
  hq φ h ▸ ha.map φ


def lift (q : S.inputs A) (a : S.Actor r.level A) (u : r.Wet A)
    (ha : a.Fits q) (hq : Allowed u.t q) : r.Wet A where
  t := u.t
  x := ha.act u.x
  y φ h := r.act.act (Actor.map φ a) (u.y φ h) (u.fit ha hq φ h)
  over φ h := by
    erw [r.e.act, ha.map_act, u.over]
    exact Actor.Fits.act_congr _ (hq φ h).symm
  natural φ ψ h h' := by
    erw [r.act.map_act]
    exact r.act.act_congr (Actor.map_comp ..).symm (u.natural ..)

end Wet

def space : Space R.k where
  obj A := Shrink.{0} (r.Wet A)
  map φ x := equivShrink _ (Wet.map φ ((equivShrink _).symm x))
  map_id _ := by
    rw [← Equiv.eq_symm_apply]
    exact Wet.ext (R.line.map_id _) ((S.atlas _).map_id _) (fun _ _ _ => rfl)
  map_comp _ _ _ := by
    rw [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
    exact Wet.ext (R.line.map_comp ..) ((S.atlas _).map_comp ..) (fun _ _ _ => rfl)


def wet : r.space A ≃ r.Wet A := (equivShrink _).symm

lemma wet_map (φ : A ⟶ B) (x) :
    r.wet (r.space.map φ x) = Wet.map φ (r.wet x) :=
  r.wet.apply_symm_apply _

def t : r.space ⟶ R.line where
  app x := (r.wet x).t
  naturality _ _ := by rw [wet_map]; rfl

def x : r.space ⟶ S.atlas r.level where
  app w := (r.wet w).x
  naturality _ _ := by rw [wet_map]; rfl

private lemma lift_congr {q : S.inputs A} {a} {u v : r.Wet A} {h hu hv} (e : u = v) :
    Wet.lift q a u h hu = Wet.lift q a v h hv := by cases e; rfl

def layer : Layer S where
  level := r.level
  space := r.space
  t := r.t
  base := r.x
  lift q a w ha hq := r.wet.symm (Wet.lift q a (r.wet w) ha hq)
  t_lift _ _ _ _ _ := by
    change (r.wet _).t = _
    rw [Equiv.apply_symm_apply]
    rfl
  base_lift _ _ _ _ _ := by
    change (r.wet _).x = _
    rw [Equiv.apply_symm_apply]
    rfl
  map_lift φ q a w ha hq := by
    apply r.wet.injective
    rw [wet_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    refine Eq.trans ?_ (r.lift_congr (r.wet_map ..).symm (hu := by exact hq.map φ))

    exact Wet.ext rfl (ha.map_act ..) (fun _ _ _ =>
      r.act.act_congr (Actor.map_comp ..) rfl)
  lift_one _ _ _ := by
    apply r.wet.injective
    rw [Equiv.apply_symm_apply]
    refine Wet.ext rfl (Actor.Fits.act_one ..) (fun _ _ _ => ?_)
    exact Eq.trans (r.act.act_congr (map_one _) rfl) (r.act.act_one _)
  lift_mul _ a b w ha hb hq := by
    apply r.wet.injective
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    refine Eq.trans ?_ (r.lift_congr (Equiv.apply_symm_apply ..).symm (hu := by exact hq))
    refine Wet.ext rfl (ha.act_mul ..) ?_
    intro B φ _ h
    exact Eq.trans (r.act.act_congr (map_mul ..) rfl)
      (r.act.act_mul _ _ _ ((r.wet w).fit ha hq φ h) ((r.wet w).fit hb hq φ h))


def dry (w : r.layer.sp A) : r.Y A :=
  (r.wet w.1).y (𝟙 A) (by erw [Space.map_id]; exact w.2)

lemma dry_over (w : r.layer.sp A) :
    r.base.app (r.dry w) = r.layer.spBase.app w := by
  rw [dry,Wet.over,Space.map_id]
  rfl

lemma y_dry (w : r.layer.sp A) (φ : A ⟶ B) :
    r.Y.map φ (r.dry w) = (r.wet w.1).y φ (by
      rw [show (r.wet w.1).t = 0 from w.2]
      exact R.zero_map _) :=
  (r.wet w.1).natural (𝟙 _) φ _ _

lemma y_congr {u v : r.Wet A} {φ : A ⟶ B} {h h'} (e : u = v) :
    u.y φ h = v.y φ h' := by cases e; rfl

def openDry : r.layer.sp ⟶ r.Y where
  app := r.dry
  naturality φ w := by
    rw [y_dry]
    have e : r.wet (r.layer.sp.map φ w).1 = _ := r.wet_map φ w.1
    exact r.y_congr e (h' := by erw [← e,Space.map_id]; exact (r.layer.sp.map φ w).2)

lemma dry_injective : Function.Injective (r.dry (A:=A)) := by
  intro w v e
  have ex := congrArg r.base.app e
  rw [dry_over,dry_over] at ex
  refine Subtype.ext (r.wet.injective (Wet.ext (w.2.trans v.2.symm) ex ?_))
  intro B φ h h'
  rw [← y_dry,← y_dry,e]


lemma dry_surjective : Function.Surjective (r.dry (A:=A)) := by
  intro y
  let u : r.Wet A := {
    t := 0
    x := r.base.app y
    y := fun φ _ => r.Y.map φ y
    over := fun _ _ => r.base.naturality ..
    natural := fun _ _ _ _ => (r.Y.map_comp ..).symm }
  have e := r.wet.apply_symm_apply u
  refine ⟨⟨r.wet.symm u,congrArg Wet.t e⟩,?_⟩
  exact (r.y_congr e (h' := R.zero_map _)).trans (r.Y.map_id y)

instance : IsIso r.openDry :=
  (Space.isIso_iff_bijective _).mpr fun _ => ⟨r.dry_injective, r.dry_surjective⟩

lemma openDry_equivariant :
    r.layer.spAct.Equivariant r.act r.openDry := by
  refine Reframe.equivariant_mk (fun _ => rfl) ?_
  intro A a w h
  have e : r.wet (r.layer.spAct.act a w h).1 =
      Wet.lift 0 a (r.wet w.1) h (allowed_zero _) :=
    r.wet.apply_symm_apply _
  exact (r.y_congr e (φ := 𝟙 _) (h' := by erw [Space.map_id]; exact w.2)).trans
    (r.act.act_congr (Actor.map_id _) rfl)



/-! Build a total map from special fibres. -/
namespace Map
variable {r} {O : Layer S} (g : Map O.reed r) (e : ℕ+)

def trace (u : O.space A) (φ : A ⟶ B)
    (h : R.line.map φ ((R.ram e).app (O.t.app u)) = (0 : R.Coord B)) :
    O.sp B :=
  ⟨O.space.map φ u,(R.ram_zero_iff e _).mp (by rwa [O.t.naturality,(R.ram e).naturality])⟩

def catchment (u : O.space A) : r.Wet A where
  t := (R.ram e).app (O.t.app u)
  x := (S.forget g.eqv.le).app (O.base.app u)
  y φ h := g.f.app (trace e u φ h)
  over φ h := by rw [g.base,← (S.forget _).naturality,← O.base.naturality]; rfl
  natural _ _ _ _ := by
    rw [← g.f.naturality]
    exact congrArg g.f.app (Subtype.ext (O.space.map_comp ..).symm)

lemma catchment_map (u : O.space A) (φ : A ⟶ B) :
    g.catchment e (O.space.map φ u) = (g.catchment e u).map φ := by
  refine Wet.ext ((O.t ≫ R.ram e).naturality ..)
    ((O.base ≫ S.forget _).naturality ..) ?_
  exact fun _ _ _ => congrArg g.f.app (Subtype.ext (O.space.map_comp ..).symm)


lemma catchment_lift (q : S.inputs A) (a : S.Actor O.level A) (u : O.space A) ha hq :
    g.catchment e (O.lift q a u ha hq) =
      Wet.lift q (Actor.lower g.eqv.le a) (g.catchment e u) (ha.lower _)
        ((ram_allowed e).mpr hq) := by
  refine Wet.ext (congrArg (R.ram e).app (O.t_lift ..)) ?_ ?_
  · simp only [catchment,Wet.lift,O.base_lift]
    exact ha.forget_act ..
  intro B φ h h'
  let v := trace e u φ h'
  have q0 : S.inputs.map φ q = 0 := ((ram_allowed e).mpr hq) φ h'
  have hs : (Actor.map φ a).Fits 0 := by rw [← q0]; exact ha.map φ
  have w : trace e (O.lift q a u ha hq) φ h = O.spAct.act _ v hs :=
    Subtype.ext ((O.map_lift ..).trans (O.lift_congr q0 rfl rfl))
  exact (congrArg _ w).trans ((g.eqv.action ..).trans
    (r.act.act_congr (Actor.lower_map ..) rfl))

def map : O.space ⟶ r.space where
  app x := r.wet.symm (g.catchment e x)
  naturality _ _ := r.wet.injective (by
    rw [wet_map,Equiv.apply_symm_apply,Equiv.apply_symm_apply,g.catchment_map])


lemma map_wet (u : O.space A) :
    r.wet ((g.map e).app u) = g.catchment e u :=
  r.wet.apply_symm_apply _

def total : O.Map r.layer where
  e := e
  le := g.eqv.le
  map := g.map e
  t x := congrArg Wet.t (g.map_wet e x)
  base x := congrArg Wet.x (g.map_wet e x)
  lift q a x h hq := by
    apply r.wet.injective
    rw [map_wet,g.catchment_lift]
    change _ = r.wet (r.wet.symm _)
    rw [Equiv.apply_symm_apply]
    exact r.lift_congr (g.map_wet e x).symm

lemma sp : (g.total e).sp ≫ r.openDry = g.f := by
  ext A x : 2
  let h : R.line.map (𝟙 A) ((R.ram e).app (O.t.app x.1)) = (0 : R.Coord A) :=
    (R.line.map_id _).trans ((R.ram_zero_iff ..).mpr x.2)
  exact (r.y_congr (φ := 𝟙 A) (h' := h) (g.map_wet e x.1)).trans
    (congrArg g.f.app (Subtype.ext (O.space.map_id _)))

end Map
end Reed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
