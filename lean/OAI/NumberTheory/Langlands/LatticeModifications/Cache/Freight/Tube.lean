module

public import OAI.NumberTheory.Langlands.AcToCategory

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Germs
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Cube

/-! Cache calibration data -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


open _root_.CategoryTheory Cuisine

variable {T : Type} {l : Filter T} {H : Heart} [Serre.Available.{0}]

/-- Data for pricing a scene on a widespread set of ticks. The predicates
`seed` and `ok` are the grain and arrow licenses for source activation.
Use with ticks high enough that all grown seeds are individually live cofinitely. -/
structure Tube (l : Filter T) (H : Heart) (M : Machine I) where
  U : UFrame I
  lamps : Lamps M
  via : AF (bowl U lamps).C H.C
  stamp : Batch M.N
  tick : T → Batch M.N
  seed : Grain M.N → Prop
  ok {v w : Grain M.N} : Shoot M v w → Prop

namespace Tube
variable (a : Tube l H M)

abbrev obj (p : T → Batch M.N) : Germs l H.C :=
  ⟨fun t => a.via (meal a.U a.lamps (p t))⟩

def send {p q : T → Batch M.N} (f : ∀ t, Tape M (p t) (q t)) :
    a.obj p ⟶ a.obj q :=
  Germs.of fun t => a.via.map (mealMap a.U a.lamps (f t))

abbrev fare (v : Grain M.N) : T → Batch M.N :=
  fun t => stack a.stamp v.box (a.tick t)

abbrev rate (v : Grain M.N) : Germs l H.C := a.obj (a.fare v)

def stroke {v w} (g : Shoot M v w) : a.rate v ⟶ a.rate w :=
  a.send fun t => (g.tape.wl a.stamp).wr (a.tick t)

/-- Zigzag of licensed edges inverted at high ticks. -/
inductive Raft : {v w : Grain M.N} → (a.rate v ≅ a.rate w) → Prop
  | atom {v w} (p : a.seed v) (q : a.seed w) (g : Shoot M v w) (h : a.ok g)
      (i : a.rate v ≅ a.rate w) (eq : a.stroke g = i.hom) : Raft i
  | refl {v} (p : a.seed v) : Raft (Iso.refl (a.rate v))
  | trans {v w u} {i : a.rate v ≅ a.rate w} {j : a.rate w ≅ a.rate u} :
      Raft i → Raft j → Raft (i ≪≫ j)
  | symm {v w} {i : a.rate v ≅ a.rate w} :
      Raft i → Raft i.symm

variable {I' : Type} {N : Machine I'} (b : Tube l H N)

/-- Allowed comparison fees at core vertices. -/
structure Gate where
  allows {v w} : (a.rate v ≅ b.rate w) → Prop

def Gate.Can {a b} (g : Gate (l := l) (H := H) (M := M) (N := N) a b) {v w}
    (i : a.rate v ≅ b.rate w) : Prop :=
  ∃ x y, ∃ (p : a.rate x ≅ b.rate y) (f : a.rate x ≅ a.rate v) (h : b.rate y ≅ b.rate w),
    a.Raft f ∧ g.allows p ∧ b.Raft h ∧ p.hom ≫ h.hom = f.hom ≫ i.hom
