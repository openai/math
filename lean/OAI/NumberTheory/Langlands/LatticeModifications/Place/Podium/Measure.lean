module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounty
import OAI.NumberTheory.Langlands.Low.Door.Basic
import OAI.NumberTheory.Langlands.Low.Cylinder
import OAI.NumberTheory.Langlands.Low.Door.Step

/-!
# Measuring and narrowing coins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac WindowOp

namespace Podium
variable [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable (d : Podium B) (b : d.R.Back) (a : d.Tuned g) {w : ℝ} {hw : 0 < w}

include b a

lemma gap_coin (u : Sigils) {x y : d.PassCut w (B.wire S u)}
    (hx : d.R.door.On hw x) (hy : d.R.door.On hw y) :
    gap (d.coin hw g u x) (d.coin hw g u y) =
      (B.fuel S).ribbon u * gap y x := by
  refine ((d.pair_coin b a hw u x hx).gap (d.pair_coin b a hw u y hy)).trans ?_
  rw [Epic.Stamp.gap_sp, d.stamp_factor]

lemma dist_coin (u : Sigils) {x y : d.PassCut w (B.wire S u)}
    (hx : d.R.door.On hw x) (hy : d.R.door.On hw y) :
    dist (d.coin hw g u x) (d.coin hw g u y) =
      (B.fuel S).ribbon u * dist x y :=
  (congrArg₂ (· + ·) (d.gap_coin b a u hx hy) (d.gap_coin b a u hy hx)).trans
    ((add_comm ..).trans (mul_add ..).symm)


open Supply
variable {p : Nat.Primes} {l : S.Scope p} {Y : ℕ → S.QuakeShape}

lemma dist_coin_div (t : Terrain l Y) (z : Badge → ℕ) (A : Badges)
    {x y : d.PassCut w (B.wire S (A.withZoom z))}
    (hx : d.R.door.On hw x) (hy : d.R.door.On hw y) :
    dist (d.coin hw g (A.withZoom z) x) (d.coin hw g (A.withZoom z) y) /
        (w * t.bounty (B.fuel S) z A) =
      dist x y / (w * t.unit B.gears (A.withZoom z)) := by
  rw [d.dist_coin b a _ hx hy, Terrain.bounty, mul_left_comm w, mul_div_mul_left]
  exact ((B.fuel S).ribbon_pos _).ne'

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

namespace Podium

open CategoryTheory.Langlands
open Low
open scoped WindowOp
variable [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable (d : Podium B)
variable {c w : ℝ}

lemma pad_tau (hw : 0 < w) {X : B.N} (Y : B.N) (t : ℝ) (p : d.PassCut w X) :
    d.pad Y ((tau t _).pull p) = (tau t _).pull (d.pad Y p) := by
  have h := (Low.port d.cast hw).ten.cyl_pull (X := X) (tau t _) Y p
  erw [wr_tau] at h
  exact h

lemma pad_down (hc : 0 < c) (le : c ≤ w) {X : B.N} (Y : B.N) (p : d.PassCut w X) :
    d.pad Y ((down (d.cast X) le).push p) =
      (down (d.cast (X ⊗ₒ Y)) le).push (d.pad Y p) :=
  cyl_push d.cast (hc.trans_le le) hc le Y p

lemma pad_narrow (hc : 0 < c) (le : c ≤ w) {X : B.N} (Y : B.N) (p : d.PassCut w X) :
    d.pad Y ((up (d.cast X) le).pull p) =
      (up (d.cast (X ⊗ₒ Y)) le).pull (d.pad Y p) := by
  rw [← (epic_down (d.cast X) le).push_pull ((up (d.cast X) le).pull p), d.pad_down hc, ← Mor.seq_pull,
    down_up, d.pad_tau (hc.trans_le le), ← down_up (d.cast (X ⊗ₒ Y)) le, Mor.seq_pull,
    (epic_down _ _).push_pull]


lemma coin_narrow (hc : 0 < c) (le : c ≤ w) (g : Foundry B S) (u : Sigils)
    {p : d.PassCut w (B.wire S u)} (hp : d.R.door.On (hc.trans_le le) p) :
    d.coin hc g u ((up _ le).pull p) =
      (d.A.op.W.down le (d.emb.op (g.lib.v u))).push (d.coin (hc.trans_le le) g u p) := by
  have h := d.R.door.up_pull hc le (d.pair_pad (g.ribbon.v u).unop hp.pair)
  have k := d.pair_pad (g.ribbon.v u).unop (hp.up_pull hc le).pair
  exact (congrArg Sb.op ((k.eq h).mpr (d.pad_narrow hc le _ p))).trans (Sb.op_pull ..)

variable [QLinear B.N]

lemma stamp_narrow (b : d.R.Back) (r : d.Tuned g) (hc : 0 < c) (le : c ≤ w)
    (u : Sigils) (p : d.PassCut w (B.wire S u)) :
    (d.stamp b r hc u).sp ((up _ le).pull p) =
      (down (d.speaker b (d.step g u)) le).push ((d.stamp b r (hc.trans_le le) u).sp p) := by
  rw [d.sp_eq, d.sp_eq, d.pad_narrow hc]
  exact Sb.op_pull ..

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
