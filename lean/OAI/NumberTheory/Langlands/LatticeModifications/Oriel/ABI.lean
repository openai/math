module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Wh
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Inlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget
public import OAI.NumberTheory.Langlands.ULPlan.Sub

/-! # Two Wh interfaces for horizontal records -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac

section

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)

abbrev bare (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :=
  (x.stage U).bill F m

abbrev port (w : (x.scene U F m).seed.Obj) (p : (bare x U F m).test.Packet) :=
  (bare x U F m).plate w p.val

abbrev step (x : Years K T) (U : UFrame I) :=
  Heart.plan U (fun i => (x i).lamp.H)


abbrev Ok (p : Batch (x.machine m).N) := (step x U).ok ((x.viewer m).obj p)

abbrev vault {p : Batch (x.machine m).N} (h : Ok U m p) := (step x U).obj _ h

/-- The claimed subobject at a batch, from receipts. -/
abbrev cut (y : ℚ) {p : Batch (x.machine m).N} (h : Ok U m p)
    (r : Receipts (x.machine m) p) : Sb (vault U m h) :=
  (step x U).sub _ (((t.duo F a m).hi y).claim r)


abbrev mark (c : Seal.Mode) (Y : Mint (bare x U F m).studio.heart)
    (S : (bare x U F m).studio.Sightline F.cone c Y)
    (w : (x.scene U F m).seed.Obj) (p : (bare x U F m).test.Packet)
    (l : (bare x U F m).roll.live w p)
    (h : Ok U m (port U F m w p).box) :=
  (Studio.Sightline.iso S w p l).hom ≫
    Y.up.map ((step x U).totalIso _ h).hom

/-- Packet reading at arbitrary mint and sightline, when total width
and yaw live: literal claim cut at the stamped plate.
-/
def RecordsAt (c : Seal.Mode) (w : (x.scene U F m).seed.Obj) (y : ℚ)
    {B : (x.venue U c F m).C.Obj} (f : B ⟶ ((x.scene U F m).gen c).obj w)
    (Y : Mint (bare x U F m).studio.heart)
    (S : (bare x U F m).studio.Sightline F.cone c Y)
    (p : (bare x U F m).test.Packet) : Prop :=
  XP.Live F a (port U F m w p).tag.width y →
    ∃ (l : (bare x U F m).roll.live w p) (h : Ok U m (port U F m w p).box),
      ∀ r : Receipts (x.machine m) (port U F m w p).box, r.Valid U →
        Same (((bare x U F m).studio.seen F.cone c Y p).map f ≫ mark U F m c Y S w p l h)
          (Y.up.map (cut t U F a m y h r).incl)

end


class WhAPI : Prop where
  /-- Liftability for horizontal records. -/
  exists_record [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {t : Narrow x} {U F a m b s}
      (hb : t.Backed U F a m b s)
      {c : Seal.Mode} (hc : c.up) (z : Seal.Mode) (w : (x.scene U F m).seed.Obj)
      (y : ℚ) (hy : 0 ≤ y) :
    ∃ (B : (x.venue U c F m).C.Obj) (f : B ⟶ ((x.scene U F m).gen c).obj w),
      Wh t U F a m c z w y f
  /-- Viewer reading. -/
  records [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {t : Narrow x} {U F a m b s}
      (hb : t.Backed U F a m b s)
      {c z w y B} {f : B ⟶ ((x.scene U F m).gen c).obj w}
      (hf : Wh t U F a m c z w y f)
      {Y : Mint (bare x U F m).studio.heart} {r : ℝ} (yes : Y.Good r)
      (S : (bare x U F m).studio.Sightline F.cone c Y)
      {p : (bare x U F m).test.Packet} (one : (bare x U F m).test.rank p = 1) :
    RecordsAt t U F a m c w y f Y S p

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
