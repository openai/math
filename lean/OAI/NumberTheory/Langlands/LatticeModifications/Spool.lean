module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Strip
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Socket
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionFire
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Flare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.Tint
public import OAI.NumberTheory.Langlands.LatticeModifications.Tints

/-!
# Placements on a strip

A pair of matched batches yields a placement. Then a trade/toll
of matrices gives a match of arrows at the placement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

namespace Heart.Clasp

variable [Serre.Available.{0}] {C : Ac.{0}} {I : Type} {U : UFrame I} {H : I → Heart}
variable {E E' : AF C (step U H).C} {X X' Y Y' : C}
variable {R S : ∀ i, (H i).C} (x : Clasp E X R) (y : Clasp E Y S)
variable (e : E = E') (a : X = X') (b : Y = Y')

def changeLeft : Clasp E' X' R :=
  (congrArg₂ (fun F Z => Clasp F Z R) e a).mp x

variable {x y} {f : Mor X Y} {f' : Mor X' Y'} {g : ∀ i, Mor (R i) (S i)}

theorem Rel.changeLeft (h : x.Rel y f g) (hf : f ≍ f') :
    (x.changeLeft e a).Rel (y.changeLeft e b) f' g := by subst e a b hf; exact h

theorem Sail.changeLeft {p} (h : x.Sail y f p g) (hf : f ≍ f') :
    (x.changeLeft e a).Sail (y.changeLeft e b) f' p g := by subst e a b hf; exact h

variable [Abel C]

theorem Tints.changeLeft {s : Sb X} {s' : Sb X'} {t}
    (h : x.Tints s t) (hs : s ≍ s') : (x.changeLeft e a).Tints s' t := by
  subst e a hs; exact h

end Heart.Clasp

namespace PIT.Viewer
variable {I : Type} {M : Machine I} (v : Viewer M) (i : I)

abbrev objRow (p : Pkt (M.N i) Grade) := (v.lamp i).eval (M.wire i p)
abbrev mapRow {p q} (f : Mat (M.R i) (M.bench i).A p q) :=
  M.torch i (v.lamp i).eye f

theorem map_heq {p q : Batch M.N} (f : MX M p q)
    {p' q' : Pkt (M.N i) Grade} {a : Mat (M.R i) (M.bench i).A p' q'}
    (hp : p' = p i) (hq : q' = q i) (ha : a ≍ f.val i (v.mask i)) :
    v.mapRow i a ≍ v.map f i := by subst hp hq ha; rfl

end PIT.Viewer

namespace Emission.Projector.Strip
open PIT Filter

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}

variable {p q r : Batch x.M.N} {p' q' r' : Batch y.M.N}
variable (s : Strip u p p') (t : Strip u q q') (w : Strip u r r')

variable (h : P.Plugged)

/-- Packet placement in a row. -/
def clasp (i) (hi : u.atRow i) :
    Heart.Clasp (u.foot i hi).lens.E
      (x.v.objRow i (s.pkt i hi).left)
      (fun j => y.v.objRow j ((s.pkt i hi).right j)) :=
  (u.foot i hi).grade.clasp (s.pkt i hi)

@[instance_reducible]
def flint (i) (hi : u.atRow i) : h.flash.Flint i (x.v.obj p i) :=
  ⟨_, (s.clasp i hi).changeLeft (h.flash_eq i (u.good i hi)).symm
    (congrArg (x.v.objRow i) (s.left i hi))⟩

open Classical in
/-- Placement in the combined step. -/
def place : h.flash.Place (x.v.obj p) (y.v.obj p') where
  row i := if hi : u.atRow i then s.flint h i hi else default
  eq := by
    filter_upwards [u.large] with i hi
    rw [dite_eq_left hi]
    filter_upwards [s.right i hi] with j he
    exact congrArg (y.v.objRow j) he

theorem place_row (i) (hi : u.atRow i) : (s.place h).row i = s.flint h i hi :=
  dite_eq_left hi

/-- Match on subobjects. -/
def Tints (m : ∀ i, Sb (x.v.obj p i)) (n : ∀ j, Sb (y.v.obj p' j)) : Prop :=
  ∀ᶠ i in x.U.f, ∀ hi, ∃ a b', (s.clasp i hi).Tints a b' ∧ a ≍ m i ∧
    ∀ᶠ j in (b.over i).f, b' j ≍ n j

variable {s t}
variable {f : MX x.M p q} {k : MX y.M p' p'} {g : MX y.M p' q'}

theorem Tints.tint {m n} (ht : s.Tints m n) : (s.place h).Tint m n := by
  filter_upwards [ht,u.large] with i hh hi
  obtain ⟨a,c,hr,ha,hb⟩ := hh hi
  change ∃ d, ((s.place h).row i).clasp.Tints (m i) d ∧
    ∀ᶠ j in (b.over i).f, d j ≍ n j
  rw [s.place_row h i hi]
  exact ⟨c,hr.changeLeft (h.flash_eq i (u.good i hi)).symm
    (congrArg (x.v.objRow i) (s.left i hi)) ha,hb⟩

theorem Trades.rel (hf : s.Trades t f g) :
    (s.place h).Rel (t.place h) (x.v.map f) (y.v.map g) := by
  filter_upwards [hf,u.large] with i hh hi
  obtain ⟨a,c,hr,ha,hc⟩ := hh hi
  unfold Flash.Place.Midd
  rw [s.place_row h i hi, t.place_row h i hi]
  have hs : (s.clasp i hi).Rel (t.clasp i hi) (x.v.mapRow i a)
      (fun j => y.v.mapRow j (c j)) := hr.fire
  refine ⟨_,hs.changeLeft (h.flash_eq i (u.good i hi)).symm
    (congrArg (x.v.objRow i) (s.left i hi)) (congrArg (x.v.objRow i) (t.left i hi))
    (x.v.map_heq i f (s.left i hi) (t.left i hi) ha),?_⟩
  filter_upwards [s.right i hi,t.right i hi,hc] with j he he' hc
  exact y.v.map_heq j g he he' hc

theorem Tolls.sail (hf : s.Tolls t f k g) :
    (s.place h).Sail (t.place h) (x.v.map f) (y.v.map k) (y.v.map g) := by
  filter_upwards [hf,u.large] with i hh hi
  obtain ⟨a,c,d,m,hr,hd,ha,hm,hc⟩ := hh hi
  unfold Flash.Place.Midd
  rw [s.place_row h i hi, t.place_row h i hi]
  have hs : (s.clasp i hi).Sail (t.clasp i hi) (x.v.mapRow i a)
      (fun j => y.v.mapRow j (m j)) (fun j => y.v.mapRow j (c j)) := hr.fire _ hd
  refine ⟨_,_,hs.changeLeft (h.flash_eq i (u.good i hi)).symm
    (congrArg (x.v.objRow i) (s.left i hi)) (congrArg (x.v.objRow i) (t.left i hi))
    (x.v.map_heq i f (s.left i hi) (t.left i hi) ha),?_,?_⟩
  · filter_upwards [s.right i hi,hm] with j he hm
    exact y.v.map_heq j k he he hm
  · filter_upwards [s.right i hi,t.right i hi,hc] with j he he' hc
    exact y.v.map_heq j g he he' hc

end Emission.Projector.Strip
end OAI.NumberTheory.Langlands.LatticeModifications
