/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Car
public import OAI.NumberTheory.RankCircuits.VF.Output
public import OAI.NumberTheory.RankCircuits.Echo.Trim
public import OAI.NumberTheory.RankCircuits.Assembly.BarSlot
public import OAI.NumberTheory.RankCircuits.Assembly.Vane
public import OAI.NumberTheory.RankCircuits.Square.STA.Section

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous HX
set_option synthInstance.maxSize 4096

structure Car.Passes {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} (c : Car X) (d : Car Y)
    (u : X ⟶ₕ Y) : Prop where
  epi : u.Surjective
  seen {f A} : c.Seen f A → d.Seen f (epi.push A)

/-- Positive of comparable magnitude. -/
@[trop_unfold] def Size (x d : ℝˢ) : Prop := 0 < x ∧ x ≼ d ∧ d ≼ x

/-- Tangent-sector slot at the indicated scales (ξ: arc length; ε: thickness). -/
@[trop_unfold] def Sector (ξ ε : ℝˢ) (s : Slot) : Prop :=
  Size s.a 1 ∧ Size s.ell ξ ∧ Size s.t ε

/-- Sector endpoints at a prime. -/
structure Grove where
  prime : Nat.Primes
  a : ℝˢ
  b : ℝˢ

namespace Grove
variable (r : Grove)
abbrev p : HPrime := std r.prime
abbrev pane (w h : ℝˢ) : Aperture := ⟨r.p,r.a,r.b,w,h⟩
def ell := hlog (r.b/r.a)


@[trop_unfold] def Well (ξ : ℝˢ) : Prop :=
  Size r.a 1 ∧ r.a < r.b ∧ Size r.ell ξ

/-- Matching slot at integer rail n; variable thickness. -/
@[trop_unfold] def Tag (ε : ℝˢ) (n : ℤ) (s : Slot) : Prop :=
  s.a = r.a * r.p.num^n ∧ s.b = r.b * r.p.num^n ∧ Size s.t ε

end Grove

variable {z : Archive}

abbrev Grove.θ (r : Grove) (z : Archive) := z.E.θ r.prime

/-- Phase-indexed slot flags (unscaled scores). -/
abbrev Expose (z : Archive) := ∀ s, ℝˢ → (z.main.X s).Flag

def coldLaw : Measure Phase := Measure.map (fun x => (x,0)) Window.gauss


/-- The cold part of a motion table. -/
structure Cold (o : VF.Output z) (swing : Expose z) (ξ ε : ℝˢ) (m : z.main.G.Mod ε⁻¹) where
  car {s} (h : Sector ξ ε s) : Car (z.main.X s)
  law {s} (h : Sector ξ ε s) : (car h).law = coldLaw
  center {s} (h : Sector ξ ε s) : (car h).Seen 0 ((o.Y s).scale ε⁻¹ m)
  motion {s} (h : Sector ξ ε s) (w x) :
    HasSt (w / (ε * hsqrt s.a)) x →
    (car h).Seen (fun u => x*u.1) ((swing s w).scale ε⁻¹ m)
  res {s t} (h : Sector ξ ε s) (k : Sector ξ ε t) :
    t.I = s.I → t ≤ s →
    (car h).Passes (car k) (z.main.res s t)


namespace Grove

variable (r : Grove) (z : Station) (s : Slot)

/-- The bar at depth h. -/
abbrev tube (h : ℝˢ) := (z.Y s r.p .canon).bar (z.G.res h)
abbrev into (h : ℝˢ) := (z.Y s r.p .canon).toBar (z.G.res h)

end Grove

variable {o : VF.Output z} {swing : Expose z}
  {ξ ε : ℝˢ} {m : z.main.G.Mod ε⁻¹}

/-- Hot part for one prime sector. -/
structure Hot (c : Cold o swing ξ ε m) (r : Grove) where
  vane : Assembly.Vane (r.θ z)
  sector {n s} : r.Tag ε n s → Sector ξ ε s
  bar {n s h} (hs : r.Tag ε n s) (H : Size h ε) : Car (r.tube z.main s h)
  bar_law {n s h} (hs : r.Tag ε n s) (H : Size h ε) :
    (bar hs H).law = vane.μ
  specialize {n s h} (hs : r.Tag ε n s) (H : Size h ε) {f A} :
    (c.car (sector hs)).Seen f A →
    (bar hs H).Seen (fun x => f (Assembly.axis (r.θ z) n x, 0))
      (z.main.barDy s r.p .canon (z.main.G.res h) A)
  bar_res {n s t h} (hs : r.Tag ε n s) (ht : r.Tag ε n t) (H : Size h ε) :
    t ≤ s →
    (bar hs H).Passes (bar ht H) ((z.main.resY s t r.p .canon).bar (z.main.G.res h))
  bar_cut {n s h h'} (hs : r.Tag ε n s) (H : Size h ε) (H' : Size h' ε)
      (le : z.main.G.res h' ≤ z.main.G.res h) :
    (bar hs H).Passes (bar hs H') ((z.main.Y s r.p .canon).barCut le)

  lens {i j s t} (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j) :
    Car (z.main.Lens s t r.p)
  lens_law {i j s t} (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j) :
    (lens hs ht ij).law = vane.μ
  lo {i j s t h} (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j) (H : Size h ε)
      (u : r.tube z.main s h ⟶ₕ z.main.Lens s t r.p) :
    u.comp (r.into z.main s h) = z.main.lo s t r.p →
    (bar hs H).Passes (lens hs ht ij) u
  hi {i j s t h} (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j) (H : Size h ε)
      (u : r.tube z.main t h ⟶ₕ z.main.Lens s t r.p) :
    u.comp (r.into z.main t h) = z.main.hi s t r.p →
    (bar ht H).Passes (lens hs ht ij) u
  focus {i j s t s' t'} (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j)
      (hs' : r.Tag ε i s') (ht' : r.Tag ε j t') :
    s' ≤ s → t' ≤ t →
    (lens hs ht ij).Passes (lens hs' ht' ij) (z.main.focus s t s' t' r.p)

  chamber {w h} (W : Size w ε) (H : Size h ε) :
    Car ((r.pane w h).chamber z.main)
  chamber_law {w h} (W : Size w ε) (H : Size h ε) :
    (chamber W H).law = vane.μ
  panel {w h} (W : Size w ε) (H : Size h ε) :
    (chamber W H).Seen 0
      (((r.pane w h).panel_surj z.main).push
        ((z.main.sec w).dy r.p ((o.K w).scale ε⁻¹ m)))
  shutter {n s w h d} (hs : r.Tag ε n s) (D : Size d ε)
      (W : Size w ε) (H : Size h ε) (fits : (r.pane w h).Fits z.main s)
      (u : r.tube z.main s d ⟶ₕ (r.pane w h).chamber z.main) :
    u.comp (r.into z.main s d) = (r.pane w h).shutter z.main s →
    (bar hs D).Passes (chamber W H) u
  trim {w h w' h'} (W : Size w ε) (H : Size h ε) (W' : Size w' ε) (H' : Size h' ε) :
    w' ≤ w → h' ≤ h →
    (chamber W H).Passes (chamber W' H') ((r.pane w h).trim z.main w' h')

/-- A motion table, including hot data at all (standard good) primes. -/
structure Table (o : VF.Output z) (swing : Expose z) (ξ ε : ℝˢ) (m : z.main.G.Mod ε⁻¹) where
  cold : Cold o swing ξ ε m
  hot (r : Grove) : r.prime ∉ z.E.bad → r.Well ξ → Hot cold r
