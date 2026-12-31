module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Bond
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Reflex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Signed
import OAI.NumberTheory.Langlands.LWireBasic

/-!
# Wires at mirror levels
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open ArithmeticIntersections Arith ArithmeticShtukas.Hedge

variable {B E : Base} {T : Tower B}

@[implicit_reducible]
def mirror (ξ : Back T E) : T.Level → (turn T ξ).Level
  | .lie q => .lie q
  | .full => .full

def mirrorTime (ξ : Back T E) : (L : T.Level) → L.Z → (mirror ξ L).Z
  | .lie _ => id
  | .full => id

variable [B.Valid] [E.Valid]

structure Mirrors (r : Reversal B.R E.R) (ξ : Back T E) : Prop where
  horizontal (L : T.Level) {X Y : B.R.NG} (f : Mor X Y) :
    (mirror ξ L).WireRat (r.ngAnti.f.map f) ↔ L.WireRat f
  tr (L : T.Level) {X Y : B.R.NG} {f : Mor X Y} (hf : L.WireRat f) (z : L.Z) :
    (mirror ξ L).arrowTr (mirrorTime ξ L z) (r.ngAnti.f.map f) =
      r.ngAnti.f.map (L.arrowTr z f)

private abbrev product (X Y : B.R.NG) : B.R.N := bip (C := B.R.N) X Y

private abbrev line {X Y : B.R.NG} (f : Mor X Y) : B.R.wires.pred (product X Y) :=
  (B.R.ng.map f).graph

private theorem mirror_line (r : Reversal B.R E.R) (X Y : B.R.NG) :
    ∃ i : IsoA (r.nAnti.f (product X Y)) (product (r.ngAnti.f Y) (r.ngAnti.f X)),
      ∀ f : Mor X Y,
      E.R.wires.map i.hom (starCut r (line f)) = line (r.ngAnti.f.map f) := by
  let x := B.R.ofNG X
  let y := B.R.ofNG Y
  let j := r.signedIso x y
  refine ⟨⟨j.hom, j.inv, j.hom_inv, j.inv_hom⟩, fun f => ?_⟩
  have e := r.signed_graph x y (B.R.ng.map f)
  rw [← Reversal.map_signedIso] at e
  exact e

variable {ξ : Back T E} {r : Reversal B.R E.R}

private theorem mirror_mem (b : Bond r T ξ) (L : T.Level) {X : B.R.N} (p : B.R.wires.pred X) :
    (mirror ξ L).D.sub.mem (starCut r p) ↔ L.D.sub.mem p := by
  cases L with
  | lie q => exact (b.lie q).1.mem p
  | full => exact b.full.1.mem p

theorem mirrors (b : Bond r T ξ) [ResolutionAPI false]
    [T.WireTransition] [(turn T ξ).WireTransition] : Mirrors r ξ := by
  have horiz (L : T.Level) {X Y} (f : Mor X Y) :
      (mirror ξ L).WireRat (r.ngAnti.f.map f) ↔ L.WireRat f := by
    obtain ⟨i, hi⟩ := mirror_line r X Y
    rw [Tower.Level.wireRat_iff, Tower.Level.wireRat_iff]
    refine and_congr (r.rat_graph (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f)) ?_
    change (mirror ξ L).D.sub.mem (line _) ↔ _
    rw [← hi, mem_iso_map, mirror_mem b]
  refine ⟨horiz, fun L {X Y f} hf z => ?_⟩
  have hm : L.D.sub.mem (line f) := ((L.wireRat_iff f).mp hf).2
  have dual : (mirror ξ L).D.eval (mirrorTime ξ L z) (starCut r (line f)) =
      starCut r (line (L.arrowTr z f)) := by
    have h : line (L.arrowTr z f) = L.D.eval z (line f) := L.arrowTr_graph hf z
    rw [h]
    cases L with
    | lie q => exact (b.lie q).1.eval z _ hm
    | full => exact b.full.1.eval z _ hm
  obtain ⟨i, hi⟩ := mirror_line r X Y
  have e := (mirror ξ L).arrowTr_graph ((horiz L f).mpr hf) (mirrorTime ξ L z)
  change _ = (mirror ξ L).D.eval _ (line (r.ngAnti.f.map f)) at e
  rw [← hi, eval_on_map _ _ _ ((mirror_mem b L _).mpr hm), dual, hi] at e
  have h := Mor.graph_injective e
  exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
