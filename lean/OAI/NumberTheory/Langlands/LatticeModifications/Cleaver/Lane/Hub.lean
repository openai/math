module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Bell
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Spoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Crate

/-! # Unary observation at each trip -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


variable (w x y j)

@[instance_reducible]
def seat (H : Hedge M) (R : Reader M (active x y j).P.Yaw) :
    Playbill M (active x y j).P.Yaw (active x y j).P.ι where
  edict := (active x y j).edict
  stamp := panel w j
  reader := R
  grove := H.grove

variable (c)

/-- Paying unary observation at yaw-zero seeds. -/
structure Hub (H : Hedge M) (g : Gear d)
    (R : Reader M (active x y j).P.Yaw) (A : Mint R.heart) where
  charge : Charge w x y c j H g
  stock : ∃ b, (seat w x y j H R).Stocked b
  healthy : (active x y j).P.Healthy
  sunlit (a : TripLog w x y c j d) : (active x y j).edict.head.Live (localSheet a).tag
  ρ : (seat w x y j H R).seeds.Rep ((active x y j).test.Rep A.metal.C).Obj
  reel : Reel (B := seat w x y j H R) A ρ
  burnished : Burnished w.viewer (ρ.row 0)
namespace Hub
variable {w x y c j}
variable {H : Hedge M} {g : Gear d}
variable {R : Reader M (active x y j).P.Yaw} {A : Mint R.heart}
variable (h : Hub w x y c j H g R A)

@[instance_reducible]
def spoke : Spoke w x y c j A H g := ⟨h.charge,h.ρ.row 0,h.burnished⟩

abbrev point (a : TripLog w x y c j d) : (seat w x y j H R).seeds.Obj :=
  (h.spoke.vertex a, 0)

/-- Retain the unary frame iso to identify the aperture's source. -/
def dot (a : TripLog w x y c j d) :
    h.spoke.spot a ≅ A.up.obj (R.obj (localSheet a)) :=
  h.reel.coin (i := h.point a) (p := live a) (h.sunlit a)

variable {h}

abbrev Move (h : Hub w x y c j H g R A) (a b : TripLog w x y c j d) :=
  H.grove.edge (h.spoke.vertex a) (h.spoke.vertex b)

variable {a b : TripLog w x y c j d}

abbrev along (e : h.Move a b) : (seat w x y j H R).seeds.edge (h.point a) (h.point b) :=
  by exact .horizontal e _

abbrev hops (e : h.Move a b) (f : Run a b) : MX M (localSheet a).box (localSheet b).box :=
  zigzag (B := seat w x y j H R) (along e) (live a) (live b) f
variable (h)

/-- Packet receipt: unary loaded plate to joint base value.
Raw incidence for coordinated moves (zero invoice branch separate).
-/
structure Wheel (V : Track (Lots (x := x) (y := y)) R.heart.C) where
  zero (a b : TripLog w x y c j d) :
    V.map (x := packet a) (y := packet b) (fun _ => 0) = 0
  coin (a : TripLog w x y c j d) : R.obj (localSheet a) ≅ V.obj (packet a)
  square (a b : TripLog w x y c j d) (u : a ⟶ b) (σ : SeedRun a b) (f k)
    (e : h.Move a b) :
    Tokened (a := live a) (b := live b) u.x f →
    Tokened (d.f.map u.s.x) k →
    MX.Same H.st.U k (g.move u.s.x) →
    e.shoot = relay a.s b.s σ.shoot (g.move u.s.x) →
    Links (coin a) (coin b) (R.map _ _ (hops e f)) (V.map (invoice a b σ f k))

end Hub
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
