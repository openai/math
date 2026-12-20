/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Scene
public import OAI.NumberTheory.RankCircuits.Echo.Toast
public import OAI.NumberTheory.RankCircuits.Echo.Spotlight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

open Prism

namespace Scene

variable {f : Scene k}

/-- A financed probe against a coherent backdrop. -/
structure Play (f : Scene k) where
  Z : k.space.Flag
  Y : k.space.Flag
  y : ∀ s, (z.X s).Flag
  fund : k.Fund f.m f.p f.w Z
  set : k.Backdrop f.m Y y
  close : Z.nd Y ≼ z.G.res f.h

namespace Play

variable (t : f.Play)

/-- A side displaying a slot probe V in a play.
We remember the full portrait to identify horizontal trace at the end. -/
structure Presents (e : Side z) (V : (z.X e.s).Flag) : Prop where
  base : e.y = t.y e.s
  probe : f.Still e.s V
  portrait : k.Portrait e.s t.Z V
  receives : k.Receives e.s t.Z V

abbrev ρ := t.Z.nd t.Y
abbrev Δ := t.Z.ntr - t.Y.ntr

end Play

/-- Aperture at a low cell u. -/
abbrev vat (f : Scene k) (u : Slot) := aperture f.p f.w u


namespace Play

def cellar (t : f.Play) (u : Slot) (B A : ((f.vat u).chamber z).Flag) :
    Cellar ((f.vat u).chamber z) where
  ε := z.G.res f.ε
  h := z.G.res f.h
  ν := z.G.res u.nu
  c := (f.vat u).capacity z
  ρ := t.ρ
  Δ := t.Δ
  η := z.G.res f.η
  B := B
  A := A
  r := t.fund.grant u.a u.b

structure Equipped (t : f.Play) (u : Slot) (B A : ((f.vat u).chamber z).Flag) : Prop where
  size : Sized f.ε f.ξ u
  spot : Fund.Spot (f.vat u) t.fund t.Y B A

variable {t : f.Play} {u : Slot}

theorem safe (s : Sized f.ε f.ξ u) : SafeWidth f.p u f.m f.w := by xtrop only [s]

theorem solid (s : Sized f.ε f.ξ u) : (f.vat u).Solid z f.m :=
  f.photo.solid s (safe s)


/-- Spotlight at the low shot. -/
theorem equip [Soundness] {l : Side z} (p : f.Face l) (s : Sized f.ε f.ξ u)
    (sub : u ≤ l.s) (base : l.y = t.y l.s) :
    ∃ A, t.Equipped u (l.shot (f.vat u) u) A := by
  have hu : u.Good k.f := by xtrop only [s,f.range]
  have hl : l.s.Good k.f := by xtrop only [p.good,f.range]
  unfold Side.shot Side.base
  rw [base,t.set.restriction hl hu sub]
  have d : (f.vat u).h ≤ 1 := by
    unfold vat
    xtrop only [f.photo.depth s (safe s)]
  obtain ⟨A,h⟩ := Fund.spot (r := f.vat u) t.fund t.set (solid s) u.b_le d hu
    (f.photo.low s (safe s))
  exact ⟨A,s,h⟩


namespace Equipped

variable {B A} (e : t.Equipped u B A)
include e

theorem scales : (t.cellar u B A).Scales := by
  dsimp only [Cellar.Scales,cellar,vat,capacity,ρ]
  have i := f.photo.capacity e.size (safe e.size)
  dsimp only at i
  generalize (aperture f.p f.w u).h * (aperture f.p f.w u).mass = c at i ⊢
  -- positivity follows relative closeness
  have j : (u.nu - c)*f.ε ≺ u.nu*f.h := by xtrop only [i,e.size]
  have p : 0 < c ∧ c ≼ u.nu := by xtrop only [i,e.size,j]
  obtain ⟨a,b,d⟩ : 0 < z.G.res f.h ∧ 0 < z.G.res f.ε ∧ z.G.res f.h ≺ z.G.res f.ε := by xrtrop only
  obtain ⟨x,y,z'⟩ : 0 < z.G.res u.nu ∧ 0 < z.G.res c ∧ z.G.res c ≤ z.G.res u.nu := by
    xrtrop only [p,i.1,i.2.1,e.size]
  refine ⟨a,b,d,x,y,z',?_,?_⟩
  · rw [←Scale.res_sub (by xtrop only [e.size]) (by xtrop only [p,e.size])]
    xrtrop only [p,j,e.size]
  exact ⟨by xrtrop only,by xrtrop only,t.Z.nd_nonneg _,t.close⟩

theorem sound : (t.cellar u B A).Sound where
  scales := e.scales
  unit := ((solid e.size).spacious f.photo.1).2.2
  close := by dsimp only [cellar,ρ]; xrtrop only [e.spot.close,f.range]
  trace := by
    dsimp only [cellar,Δ]
    xrtrop only [e.spot.trace,e.spot.base_trace,f.range]

theorem rebate [Soundness] :
    let k' := t.cellar u B A
    0 ⪯ₒ[k'.ν * k'.h] k'.r := by
  have h : Shell f.p u.a u.b := (solid e.size).ok.shell
  dsimp only [cellar]
  xrtrop only [t.fund.nonneg h,e.size,f.range]


theorem fee {v X} (fit : (f.vat u).Fits z v)
    (x : X.Fits f.m) (l : k.Receives v t.Z X) :
    (t.cellar u B A).c * A.nowe ((f.vat u).φ z v X) 0 ≤ₐ[z.G.res f.m.v] (t.cellar u B A).r := by
  have i := e.spot.owes fit x l
  have j := A.nowe_eq ((f.vat u).φ z v X) 0
  rw [Flag.owe_zero,eq_div_iff (Obj.volumeUnit_pos _).ne',
      (solid e.size).area f.photo.1] at j
  rw [←j] at i
  change _ * (z.G.res f.w * (t.cellar u B A).c) ≤ₐ[z.G.res f.m.v]
    (t.cellar u B A).r * z.G.res f.w at i
  xrtrop only [i,f.range]

end Equipped
end Play
end Scene
end OAI.NumberTheory.RankCircuits.SQ.Setup
