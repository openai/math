/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.HX.Bar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

namespace Params
open Classical
variable (z : Params)

/-- Permitted q-exponent. -/
@[trop_unfold] def Seat (q : ℕˢ) := z.d.Mod (z.load q)

/-- Unwind q turns on the slot side. -/
@[internal] def unwind (p : HPrime) (q : ℕˢ) (m : Mode) :=
  if p = z.q then m.twist (-(q : ℤˢ)) else m

end Params

/-- Square via subobjects. -/
def Mounts {G : Scale} {kx : Sig G} {C : HX G kx} {X X' Y Y' : C.Obj} {Z : X.Sub} {Z' : X'.Sub}
    (f : X ⟶ₕ X') (g : Y ⟶ₕ Y') (π : Z.obj ⟶ₕ Y) (π' : Z'.obj ⟶ₕ Y') :=
  ∃ h : f.image Z ≤ Z', π'.comp (f.subMap Z Z' h) = g.comp π

open Classical

/-- Double bar, tray and pour: present a single-bar slot as a subquotient
in a fixed double-bar one; compare with the middle-window construction
on sections. `q` in `tray`/`pour` is an exponent for the distinguished
prime (`z.q`); `unwind` for compensating mode adjustment. -/
class TrayPage (z : Plates plain) : Prop where

  free_Y₂_mass {s p} :
    z.Live s → z.Has p → (z.Y₂ s p).Free (2*z.B) (z.unit * z.G.res s.mu)

  ey₂_wide {s p x} :
    z.Live s → z.Has p → z.Wide x →
    (z.ey₂ s p x).Surjective ∧
      (z.ey₂ s p x).ker.zone = z.red₂ p (z.ev s x).ker.zone

  roll_le_tray {s p q} :
    z.Live s → z.Has p → z.Seat q → ∀ m, (z.Y₂ s p).rollIm z.B ≤ z.tray s p q m

  pour_surj {s p q} :
    z.Live s → z.Has p → z.Seat q → ∀ m, (z.pour s p q m).Surjective

  pour_ker {s p q} :
    z.Live s → z.Has p → z.Seat q → ∀ m, (z.pour s p q m).ker = (z.tray s p q m).obj.rollIm z.B

  tray_unwind {s p q} :
    z.Live s → z.Has p → z.Seat q →
    z.tray s p q (z.unwind p q .canon) = (z.Y₂ s p).rollIm (z.B/2)

  tray_dim_mass {s p q m} :
    z.Live s → z.Has p → z.Seat q → z.Valid m →
    (z.tray s p q m).dim = (3*z.B/2) * (z.unit * z.G.res s.mu) +
      z.cost s p m - (if p = z.q then (z.unit * z.G.res (z.fare z.q q * s.nu)) else 0)

  pour_sub {s p q m n} :
    z.Live s → z.Has p → z.Seat q → z.Valid m → z.Valid n → z.Sub s p m n →
    Mounts (Hom.id _) (z.changeY s p m n) (z.pour s p q m) (z.pour s p q n)

  ey₂_vy₂ {s p x y A} :
    z.Live s → z.Has p → z.Pass x y A →
    (z.ey₂ s p y).comp (z.vy₂ p x y A) = (z.ver₂ s p A).comp (z.ey₂ s p x)

  res₂_ey₂ {s t p x} :
    z.Live s → t ≤ s → z.Has p → z.Width x →
    (z.res₂ s t p).comp (z.ey₂ s p x) = z.ey₂ t p x

  pour_res {s t p q m} :
    z.Live s → t ≤ s → z.Has p → z.Seat q → z.Valid m →
    Mounts (z.res₂ s t p) (z.resY s t p m) (z.pour s p q m) (z.pour t p q m)

  pour_ver {s p q m n A} :
    z.Live s → z.Has p → z.Seat q → z.Valid m → z.Valid n →
    z.OK A → z.FliesV s p m n A →
    Mounts (z.ver₂ s p A) (z.verY s p m n A) (z.pour s p q m) (z.pour s p q n)

  pour_ey {s p q x} :
    z.Live s → z.Has p → z.Seat q → z.Width x →
    Mounts ((z.ver₂ s p (z.powMat z.q q)).comp (z.ey₂ s p x)) (z.ey s p x)
      (z.slice x p) (z.pour s p q .canon)

  pour_more {s p q q' m} :
    z.Live s → z.Has p → z.Seat q → z.Seat q' → z.Valid m → q ≤ q' →
    Mounts (z.ver₂ s p (z.powMat z.q ((q':ℤˢ)-(q:ℤˢ)))) (Hom.id _)
      (z.pour s p q m) (z.pour s p q' m)

namespace Plates
export TrayPage (free_Y₂_mass ey₂_wide roll_le_tray pour_surj pour_ker tray_unwind tray_dim_mass
  pour_sub ey₂_vy₂ res₂_ey₂ pour_res pour_ver pour_ey pour_more)
end Plates

namespace Plates
variable (z : Plates plain)

/-- Intrinsic tail over a restriction, via mounting (in a general mode the
kernel of hot restriction is not presumed to be the tail). -/
def edge (s t : Slot) (p : HPrime) (m : Mode) : (z.Y s p m).Sub :=
  (z.pour s p 0 m).image ((z.tray s p 0 m).inc.preimage (z.res₂ s t p).ker)

@[legal] theorem legal_edge : Legal z.edge := by unfold edge; legal

end Plates

/-- Cleared flights preserve intrinsic tails. -/
class EdgePage (z : Plates plain) : Prop where
  fly_edge_cleared {s t p m n A} :
    z.Live s → t ≤ s → z.Has p → z.Valid m → z.Valid n →
    z.Flies s p m n A → z.Flies s p .canon .canon A →
    (z.fly s p m n A).image (z.edge s t p m) ≤ z.edge s t p n

namespace Plates
export EdgePage (fly_edge_cleared)
end Plates

end OAI.NumberTheory.RankCircuits.Square
