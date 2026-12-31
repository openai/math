module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Completion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.WallUI

/-! # Building the actual tape -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable [PNT.PrimeTheorem] [HaveTapeTransfer] [ModesTheory.{0}]
variable [HaveTapeDepth] [WallUI]

private theorem buildScene [GoodModelAPI] [Ambient T] (h : B.Live U)
    (e : ∀ p, PlaceBridge a (fun _ => P.place p) (Q.place p)) (vq : Q.ValidOn t.uses) :
    Nonempty (Scene B a Q) := by
  let ui := WallUI.wall_ui h
  let wall A w := a.bridge (ui A w)
  have deg (A) (w) := tendsto_nhds_unique (wall A w).tendsto_deg (h.wall_deg A w)
  let s : Session B a Q := {
    toLive := h
    window := e
    places := vq
    dst := fun A w => a.lim (ui A w)
    shell := fun A w => (wall A w).bare
    accepts := fun _ => ⟨_,Canopy.bare_drops ..⟩
    discount := fun A w => (deg A w).le
    fair := by intro A u w hw; rw [deg,deg]
  }
  exact ⟨{
    toLive := h
    window := e
    tape := s.tape
    valid := s.valid
    full := s.complete.2
    mult := rfl
    uses := rfl
    paper := s.road
    wall := wall
    ev := fun A w => ((s.ev A w).unique (Canopy.bare_drops _ (wall ..) _)).symm
    res := fun A C w => ((s.res A C w).unique (Canopy.bare_drops (wall ..) (wall ..) _)).symm
    rad := fun p A u w => ((s.radS p A u w).unique
      (Canopy.bare_drops (wall ..) (wall ..) _)).symm
    radT := fun _ _ _ => rfl
    cross := fun _ _ _ _ _ _ => (Canopy.cross_bare ..).symm
  }⟩

theorem SceneAPI.complete : SceneAPI where
  exists_scene := buildScene

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
