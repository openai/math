module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Rebate
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Contour
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.HotProd
public import OAI.NumberTheory.ShaFiniteness.Initial.ProdFits

/-!
# Generators for the real WC
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RCPortal.Deck
variable [H.Rolls] {V : Venue K R}
  {D : Stage} {hotStage : FinPlace K → Stage}
  {M : ∀ v, (hotStage v).Motion}
  {d : Deck V D M}

variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}
  {a : R.Bundle X X'} {b : R.Bundle Y Y'}


variable {F J : Contour D M}

/-- One label for each seed. -/
structure Stamp (d : Deck V D M) (F : Contour D M) : Type 2 where
  X : C.Obj
  X' : HPrime → H.Obj
  a : R.Bundle X X'
  s : d.Seed a F

def Arrow (x : d.Stamp F) (y : d.Stamp J)
    (f : F.obj ⟶ₒ J.obj) (g : ∀ v, F.loc v ⟶ₜ J.loc v) : Prop :=
  ∃ r w, x.a.Arrow y.a r w ∧ x.s.cold.map y.s.cold r = f ∧
    (fun v => (x.s.hot v).map (y.s.hot v) (w (std v.1))) = g

theorem Arrow.sends {x : d.Stamp F} {y : d.Stamp J} {f g} (h : Arrow x y f g) (v) :
    (g v).Sends (F.base v) (J.base v) := by
  obtain ⟨_,_,_,rfl,rfl⟩ := h
  exact x.s.sends ..

variable [C.Compact] [R.Graded] [R.IsFree]
  [D.Full] [D.Bounded] [∀ v, (hotStage v).Full] [∀ v, (hotStage v).Bounded]


@[implicit_reducible]
def ink (a : R.Bundle X X') (h : Fits a)
    {obj : D.Obj} {loc : ∀ v, Tower (M v)} {base : ∀ v, (loc v).Lat}
    (l : d.cold.Link X obj) (k : ∀ v, (d.hot v).Link (X' (std v.1)) (loc v))
    (e : ∀ v, (k v).base = base v) : Ink d.Stamp obj loc base :=
  let o := d.contourLaw.exists_red a h l k
  ⟨o.choose,o.choose_spec.1, _,_,a,l,k,h,e,o.choose_spec.2⟩

@[implicit_reducible]
def Stamp.prod (x : d.Stamp F) (y : d.Stamp J) :
    Ink d.Stamp (F.obj ×ₒ J.obj) (fun v => F.loc v ×ₜ J.loc v)
      (fun v => (F.base v).prod (J.base v)) :=
  ink (x.a.prod y.a) (x.s.fits.prod y.s.fits) (x.s.cold.prod y.s.cold)
    (fun v => (x.s.hot v).prod (y.s.hot v))
    (fun v => by rw [Heat.Link.base_prod, x.s.base,y.s.base])

structure Funds (_ : Deck V D M) (wt : FinPlace K → ℝ) : Prop where
  unit : ∀ v, (M v).unit = 1
  weight : ∀ v, wt v = (Module.finrank ℚ K : ℝ)⁻¹
  any : ∃ X X', ∃ a : R.Bundle X X', Fits a


namespace Funds
variable (p : d.Funds wt)

@[implicit_reducible]
def kit (p : d.Funds wt) : Kit wt where
  C := D
  H := hotStage
  motion := M
  pos v := by
    rw [p.weight, inv_pos]
    exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K)
  unit := p.unit
  cFull := inferInstance
  cBounded := inferInstance
  hFull _ := inferInstance
  hBounded _ := inferInstance
  Label := d.Stamp
  d x := x.s.deg
  prod := Stamp.prod
  Arrow := Arrow


instance : p.kit.Law where
  has := by
    obtain ⟨_,_,a,h⟩ := p.any
    exact ⟨_, ⟨(ink a h (d.cold.root _ h.dim)
      (fun v => (d.hot v).root _ ⟨_,a.free (V.has v.1),h.dim⟩)
      (fun _ => rfl)).label⟩⟩
  rank_red x := x.s.rank_red
  red_top x := x.s.red_top
  red_bot x := x.s.red_bot
  d_bot x := x.s.deg_bot
  good_top x := x.s.good_top
  bdd x := x.s.deg_bdd
  usc x := x.s.usc
  id x := ⟨_,_, x.a.arrow_id,x.s.cold.map_id,funext fun v => (x.s.hot v).map_id⟩
  zero x y := ⟨_,_, x.a.arrow_zero y.a,x.s.cold.map_zero _,funext fun v => (x.s.hot v).map_zero _⟩
  comp := by
    rintro _ _ _ x y z _ _ _ _ ⟨_,_,h,rfl,rfl⟩ ⟨_,_,k,rfl,rfl⟩
    exact ⟨_,_, h.comp k, x.s.cold.map_comp y.s.cold z.s.cold _ _,
      funext fun v => (x.s.hot v).map_comp (y.s.hot v) (z.s.hot v) _ _⟩
  add := by
    rintro _ _ x y _ _ _ _ ⟨_,_,h,rfl,rfl⟩ ⟨_,_,k,rfl,rfl⟩
    exact ⟨_,_, h.add k, x.s.cold.map_add y.s.cold _ _,
      funext fun v => (x.s.hot v).map_add (y.s.hot v) _ _⟩
  neg := by
    rintro _ _ x y _ _ ⟨r,w,h,rfl,rfl⟩
    refine ⟨_,_, h.neg, ?_, funext fun v => ?_⟩
    · rw [eq_neg_iff_add_eq_zero, ← Cold.Link.map_add, neg_add_cancel, Cold.Link.map_zero]
    · simp only [Pi.neg_apply]
      rw [eq_neg_iff_add_eq_zero, ← Heat.Link.map_add, neg_add_cancel, Heat.Link.map_zero]
  fst x y := ⟨_,_, x.a.arrow_fst y.a, x.s.cold.map_fst y.s.cold,
    funext fun v => (x.s.hot v).map_fst (y.s.hot v)⟩
  snd x y := ⟨_,_, x.a.arrow_snd y.a, x.s.cold.map_snd y.s.cold,
    funext fun v => (x.s.hot v).map_snd (y.s.hot v)⟩
  inl x y := ⟨_,_, x.a.arrow_inl y.a, x.s.cold.map_inl y.s.cold,
    funext fun v => (x.s.hot v).map_inl (y.s.hot v)⟩
  inr x y := ⟨_,_, x.a.arrow_inr y.a, x.s.cold.map_inr y.s.cold,
    funext fun v => (x.s.hot v).map_inr (y.s.hot v)⟩
  sends h := Arrow.sends h
  carries := by
    rintro _ _ x y _ _ ⟨_,_,h,rfl,rfl⟩ v _ _ le
    exact x.s.carries y.s v (h.spec (V.has v.1)) le
  rebate := by
    rintro _ _ x y _ _ ⟨_,_,h,rfl,rfl⟩
    exact x.s.rebate y.s p.unit p.weight h

end OAI.NumberTheory.ShaFiniteness.RCPortal.Deck.Funds
