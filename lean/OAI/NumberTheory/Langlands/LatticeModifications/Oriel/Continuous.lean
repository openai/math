module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Range
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Track

/-! # Adding X-ray slices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

variable {c : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
    (v : Monocle t U F a m)
    (S : (bare x U F m).studio.Sightline F.cone c Y)
    {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
    {f : B ⟶ ((x.scene U F m).gen c).obj w}

variable {p q : (bare x U F m).test.Packet}
variable [CastLaw]
variable {r : ℝ} (good : Y.Good r) {b s} (hb : t.Backed U F a m b s)
variable {n : ℕ} (pr : (t.bill U F a m).Stocked n)

def beamSlice (l : BareLive p a w y) :
    Slice (bare x U F m).studio w p :=
  ⟨l.white, _, v.fee (xray_bino pr l).paid, v.fee_monic _⟩

variable [OpenWater]
include hb


lemma beam_moves (l : BareLive p a w y) (k : BareLive q a w y)
    (g : p ⟶ q)
    (lab : (bare x U F m).test.label p = (bare x U F m).test.label q) :
    (beamSlice v pr l).moves (beamSlice v pr k) g := by
  have h := xray_bino pr l
  have j := xray_bino pr k
  let B := bare x U F m
  let φ := (B.edict.program.rep g).wl (B.context w).sheet.box
  exact ⟨_,v.natural_equal h.paid j.paid hb
      (port_width lab w) (h.yaw.trans j.yaw.symm) φ⟩

include good pr in
theorem watches_totals :
    Test.ClosedTotals (S := (bare x U F m).test) (fun p => Watches v S p f y) := by
  intro ι i p q lab u d e h
  refine (watches_iff pr v S).mpr fun l => ?_
  have k (j) : BareLive (q j) a w y := by
    unfold BareLive
    rw [port_width (lab j) w]; exact l
  exact Slice.total S (beamSlice v pr l) f good (fun j => beamSlice v pr (k j))
    u d e (fun j => beam_moves v hb pr l (k j) _ (lab j).symm)
    (fun j => beam_moves v hb pr (k j) l _ (lab j))
    fun j => (watches_iff pr v S).mp (h j) (k j)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
