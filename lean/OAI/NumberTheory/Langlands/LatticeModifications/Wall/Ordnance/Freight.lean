module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bring

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}


abbrev Freighter (f : Chord A σ B τ) {X Y} (x : b.shelf.Active X) (y : d.shelf.Active Y) :=
  (b.quote X x).Leg (d.quote Y y) f.call f.width

structure Freight (b : A.ChartBook σ) (d : B.ChartBook τ) (f : Chord A σ B τ) where
  ships : ∀ {X Y} {x : b.shelf.Active X} {y : d.shelf.Active Y}, Freighter f x y → Prop

namespace Freight

def localRoute (b : A.ChartBook σ) : Freight b b (.refl ..) :=
  ⟨fun {X Y _ _} i => (Chord.refl ..).Reserved (b.booking X) (b.booking Y) i.map⟩

variable (p : Freight b d f)

structure Good : Prop where
  launch {X} (x : b.shelf.Active X) :
    ∀ᶠ Y : B.Rig in atTop, ∀ y : d.shelf.Active Y, ∃ i : Freighter f x y, p.ships i
  unique {X Y} {x y} {i j : Freighter (b := b) (d := d) (X := X) (Y := Y) f x y} :
    p.ships i → p.ships j → i = j
  pre {X X' Y} {x : b.shelf.Active X} {x' : b.shelf.Active X'} {y : d.shelf.Active Y}
    {i : Freighter (.refl ..) x x'} {j : Freighter f x' y} :
    (localRoute b).ships i → p.ships j → p.ships (j.after i)
  post {X Y Y'} {x : b.shelf.Active X} {y : d.shelf.Active Y} {y' : d.shelf.Active Y'}
    {i : Freighter f x y} {j : Freighter (.refl ..) y y'} :
    p.ships i → (localRoute d).ships j → p.ships (i.thenEq j)


def Settles (s : b.Spot → ℂ) (t : d.Spot → ℂ) :=
  ∀ᶠ X : A.Rig in atTop, ∀ᶠ Y : B.Rig in atTop,
    ∀ {x : b.shelf.Active X} {y : d.shelf.Active Y} (i : Freighter f x y),
      p.ships i → ∀ m, t ⟨_,y,m⟩ = s ⟨_,x,i.meter m⟩

def Carries (u : b.Prices) (v : d.Prices) :=
  ∃ s t, Settles p s t ∧ u = s ∧ v = t

variable {p}

lemma Carries.settles {s t} (h : p.Carries (s : b.Spot → ℂ) (t : d.Spot → ℂ)) :
    p.Settles s t := by
  obtain ⟨s',t',h,e,g⟩ := h
  filter_upwards [h,(ChartBook.in_season _).mp (Germ.coe_eq.mp e)] with X h xeq
  filter_upwards [h,(ChartBook.in_season _).mp (Germ.coe_eq.mp g)] with Y h yeq x y i hi m
  exact (yeq ..).trans ((h i hi m).trans (xeq ..).symm)

lemma Settles.carries {s t} (h : p.Settles s t) : p.Carries s t := ⟨_,_,h,rfl,rfl⟩

lemma carries_zero : p.Carries 0 0 :=
  ⟨0,0,.of_forall fun _ => .of_forall fun _ _ _ _ _ _ => rfl,rfl,rfl⟩



lemma Carries.add {u u' v v'} (h : p.Carries u v) (g : p.Carries u' v') :
    p.Carries (u+u') (v+v') := by
  obtain ⟨s,t,h,rfl,rfl⟩ := h
  obtain ⟨s',t',g,rfl,rfl⟩ := g
  refine ⟨s+s',t+t',?_,rfl,rfl⟩
  filter_upwards [h,g] with _ h g
  filter_upwards [h,g] with _ h g _ _ i hi m
  exact congrArg₂ (· + ·) (h i hi m) (g i hi m)

lemma Carries.smul (z : ℂ) {u v} (h : p.Carries u v) :
    p.Carries (z • u) (z • v) := by
  obtain ⟨s,t,h,rfl,rfl⟩ := h
  refine ⟨z • s,z • t,?_,rfl,rfl⟩
  filter_upwards [h] with _ h
  filter_upwards [h] with _ h _ _ i hi m
  exact congrArg (z • ·) (h i hi m)

lemma Carries.unique {u v w} (h : p.Carries u v) (g : p.Carries u w)
    (pg : p.Good) (sb : b.Scaffold) : v = w := by
  obtain ⟨s,t,h,rfl,rfl⟩ := h
  induction w using Germ.inductionOn with | _ r =>
  let := sb.ample
  obtain ⟨X,x,h,g⟩ := (sb.active.and (h.and g.settles)).exists
  apply Germ.coe_eq.mpr
  apply (ChartBook.in_season _).mpr
  filter_upwards [h,g,pg.launch x] with _ h g l y m
  obtain ⟨i,hi⟩ := l y
  exact (h i hi m).trans (g i hi m).symm

end Freight


def ChartBook.stable (b : A.ChartBook σ) : Submodule ℂ b.Prices where
  carrier := {u | (Freight.localRoute b).Carries u u}
  zero_mem' := Freight.carries_zero
  add_mem' := Freight.Carries.add
  smul_mem' z := Freight.Carries.smul z

lemma Meter.ext_eval {q : Counter S σ} {u v : Meter q}
    (h : ∀ s, u.eval s = v.eval s) : u = v := by
  cases u; cases v
  cases funext h
  rfl

lemma Quote.Leg.meter_after {X X' Y} {x : b.shelf.Active X} {x' : b.shelf.Active X'}
    {y : d.shelf.Active Y} (j : Freighter f x' y) (i : Freighter (.refl ..) x x') (m) :
    (j.after i).meter m = i.meter (j.meter m) :=
  Meter.ext_eval fun s => congrArg m.eval (j.script_after i s)

lemma Quote.Leg.meter_thenEq {X Y Y'} {x : b.shelf.Active X} {y : d.shelf.Active Y}
    {y' : d.shelf.Active Y'} (i : Freighter f x y) (j : Freighter (.refl ..) y y') (m) :
    (i.thenEq j).meter m = i.meter (j.meter m) := by
  refine Meter.ext_eval fun s => congrArg m.eval ?_
  rw [show (i.thenEq j).hom = j.hom.comp i.hom from
    j.good.deskHom_comp i.good (d.quote _ y).healthy (d.quote _ y').healthy,
    Desk.Hom.script_comp]


namespace Freight

variable {p : Freight b d f}

lemma Good.ferried (pg : p.Good) (sb : b.Scaffold) {u} (hs : u ∈ b.stable) :
    ∃ v, p.Carries u v := by
  classical
  induction u using Germ.inductionOn with | _ s =>
  change (localRoute b).Carries s s at hs
  let := sb.ample
  obtain ⟨X,x,h⟩ := (sb.active.and hs.settles).exists
  let t : d.Spot → ℂ := fun r =>
    if e : ∃ i : Freighter f x r.active, p.ships i then
      s ⟨_,x,e.choose.meter r.meter⟩
    else 0
  refine ⟨t,Settles.carries ?_⟩
  filter_upwards [h,sb.reserved x] with X' h a
  apply Eventually.of_forall
  intro Y x' y j hj m
  obtain ⟨i,hi⟩ := a x'
  have k := pg.pre hi hj
  have e : ∃ i : Freighter f x y, p.ships i := ⟨_,k⟩
  dsimp only [t]
  rw [dite_eq_left e,pg.unique e.choose_spec k]
  suffices s ⟨_,x,(j.after i).meter m⟩ = _ from this
  erw [Quote.Leg.meter_after]
  exact (h i hi _).symm


lemma Carries.stable {u v} (h : p.Carries u v) (pg : p.Good) (sb : b.Scaffold) :
    v ∈ d.stable := by
  obtain ⟨s,t,h,rfl,rfl⟩ := h
  let := sb.ample
  obtain ⟨X,x,h⟩ := (sb.active.and h).exists
  change (localRoute d).Carries t t
  apply Settles.carries
  filter_upwards [h,pg.launch x] with Y h₁ k
  filter_upwards [h] with Y' h₂ y y' i hi m'
  obtain ⟨j,hj⟩ := k y
  erw [h₂ _ (pg.post hj hi) m', h₁ j hj _, Quote.Leg.meter_thenEq]


lemma Good.linear (pg : p.Good) (sb : b.Scaffold) :
    ∃ F : b.stable →ₗ[ℂ] d.Prices, ∀ u, p.Carries u.1 (F u) := by
  choose F h using fun u : b.stable => pg.ferried sb u.prop
  exact ⟨⟨⟨F,fun u v => (h _).unique ((h u).add (h v)) pg sb⟩,
    fun z u => (h _).unique ((h u).smul z) pg sb⟩,h⟩

end Freight

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
