module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Spur.IllumSpur
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Duet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet

/-! # Track from slicing -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory Probe Lab

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {a : ℚ} {t : XP.Narrow (f.years I)}
local notation "X₀" => f.bare U F m c
local notation "X₁" => f.paid U F m c t a


variable {O : Objective (f.years I) U F m}

lemma supports (p : O.Token) : F.supports (O.w p) :=
  (O.edict.ok_iff.mp p.ok).approaches.supports

structure Bearing (O : Objective (f.years I) U F m) : Prop where
  inject {x y c d} : F.supports x → F.supports y →
    O.head.label x c = O.head.label y d → x = y ∧ c = d
  linear (x y c d) (q : ℚ) :
    O.head.label x c + q • O.head.label y d = O.head.label (x+q•y) (c+q•d)

lemma bareBearing : Bearing X₀ where
  inject hx hy e :=
    ⟨hx.extend_pack.symm.trans ((congrArg _ e).trans hy.extend_pack),
      show Eq (α := Idle) _ _ from Subsingleton.elim ..⟩
  linear x y _ _ q := by
    change F.pack x + q • F.pack y = F.pack (x+q•y)
    rw [map_add,map_smul]

lemma paidBearing : Bearing X₁ where
  inject hx hy e :=
    ⟨hx.extend_pack.symm.trans ((congrArg _ (funext fun i => congrFun e (some i))).trans hy.extend_pack),
      congrFun e none⟩
  linear x y c d q := by
    change XP.duo (F.pack x) c + q • XP.duo (F.pack y) d = XP.duo (F.pack (x+q•y)) _
    rw [XP.duo_smul,XP.duo_add,map_add,map_smul]

namespace Spur
variable {σ : Type} [Finite σ] {d : σ → ℕ}
local notation "M" => Years.machine (f.years I) m



variable {x v : Qty} {b w : O.D} {i : σ} {z : σ → ℚ}

structure Pass (O : Objective (f.years I) U F m)
    (r : Ruler M O.D (Line ℚ d)) (s : Stencil σ O.ι)
    (i : σ) (z : σ → ℚ) (x : Qty) (b : O.D) (v : Qty) (w : O.D) : Prop where
  k : r.Calibrated O.edict s
  bear : Bearing O
  hx : F.supports x
  hv : F.supports v
  origin : s.label z = O.head.label x b
  dir : s.dir i = O.head.label v w
  quiet {x y} (h : x ⟶ y) : MX.Uses U (fun _ => ⊥) (r.reel.map h)

variable {r : Ruler ((f.years I).machine m) O.D (Line ℚ d)}
variable {s : Stencil σ O.ι}

namespace Pass
variable (p : Pass O r s i z x b v w)
include p

omit [Serre.Available] in
lemma calib : (slice d z i r).Calibrated O.edict
    (strip (O.head.label x b) (O.head.label v w)) := by
  rw [← p.origin,← p.dir]
  exact cal _ _ _ p.k

lemma eqs (q : ℚ) :
    let t := (slice d z i r).tag (ln _ q)
    t.width = x + q • v ∧ t.yaw = b + q • w :=
  p.bear.inject (supports (O := O) (p.calib.pencil.f.obj (ln _ q)))
    (p.hx.add (show F.supports (q • v) from fun i hi => by simp [p.hv i hi]))
    ((p.calib.label (pt q)).trans ((strip_label ..).trans (p.bear.linear _ _ _ _ _)))

@[instance_reducible]
def track : Track O (d i) x b v w where
  s := _
  ruler := _
  calibr := p.calib
  quiet _ := p.quiet _
  width q := (p.eqs q).1
  yaw q := (p.eqs q).2
  origin := rfl
  dir := rfl

end Pass
end Spur

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
