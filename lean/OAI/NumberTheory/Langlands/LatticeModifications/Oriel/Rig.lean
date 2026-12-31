module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Accept
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Iris

/-! # Rig for flight -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false


variable (t U F a m c z b s)

/-- Rig: deferred paid display, and tabs for evaluating reliefs. -/
structure Rig (d : σ → ℕ) where
  up : c.up
  backed : t.Backed U F a m b s
  k : Stereoscope t U F a m d
  high : Tendsto k.s.label atTop atTop
  v : Monocle t U F a m
  Y : Mint (bare x U F m).studio.heart
  good : Y.Good 1
  S : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y)
  tabloid : (x.venue U c F m).C ⟶ (tab t U F a m z).C
  V : Voucher tabloid
  billed : Billed tabloid
  j : Light (tab t U F a m z).C (silver Y.metal) d
  shines : Light.Shines j F.cone k.s (tab t U F a m z).P.price 1

  atPoint (u) : (pour t U F a m z).h ⋙ sight j u ≅
    (t.bill U F a m).studio.seen (wedge F a).cone z (v.mint Y) (k.point' (bundle d u)) ⋙
      (silverIn Y.metal).h

variable {t U F a m b s c z}

namespace Rig

variable (r : Rig t U F a m b s c z d)


abbrev metal := silver r.Y.metal
abbrev glass := (silverIn r.Y.metal).h

abbrev viewer (p) :=
  (t.bill U F a m).studio.seen (wedge F a).cone z (r.v.mint r.Y) p

abbrev Lens (u) (p) :=
  (pour t U F a m z).h ⋙ sight r.j u ≅ r.viewer p ⋙ r.glass

variable (w : (x.scene U F m).seed.Obj) {y : ℚ} (hy : 0 ≤ y)

abbrev rises :=
  ((t.scene U F a m).gen z).map (ease t U F a m w hy)

abbrev edge := Oriel.edge r.V (rises (t := t) (z := z) (a := a) w hy)

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
