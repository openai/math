module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Icing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Boulevard
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trundle

/-!
# Reading panel prices on Trim

Supplement. At high chain jet level
the class can be read even there (not just after pulling to Raw):

* The cover by Raw **with all Trim arrows retained** detects Trim price classes.
* On the cover, icing from any Batan reads exactly Raw prices along key.
* Key really uses the gauges given by any full frame and gauge lifts.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open _root_.CategoryTheory AG Space GD

variable {R : Roster} {S : Shape R} {m : ℕ} {l : ℕ∞} [S.Tidy]

section
variable [S.Boulevard] [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ChernAPI R.k]

/-- Icing is the unique Trim class giving the panel formula on this presentation. -/
theorem Batan.icing_eq_iff (h : S.Fits 1 m) (k : S.Fits m l)
    (b : S.Batan) (w : S.Panel → ℝ) (c) :
    b.icing h.le w = c ↔
      linePull (S.key k) (linePull (S.forgetMap h.le) (S.widthPrice w)) =
        linePull (S.curbMap k) c := by
  have inj := Rattle.restrict_detects (S.bridge_zar k) (S.street m)
  rw [← inj.eq_iff]
  change (linePull (S.curbMap k) _ = linePull (S.curbMap k) _) ↔ _
  rw [icing, ← b.bridgePrice h, ← linePull_trans, ← linePull_trans]
  rw [frost_pull (F' := (S.key k).trans (S.bridgeMap h)) (key_bridge k h).symm]

end

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pilot Race Profile

/-- On curb arrows, key's transition gauges at panels really are the
changes between full frame lifts for any lift of the Trim basis change:
`received` includes input gauge (Frobenius twist) and gauges
entering vertices from previous edges; `outgoing` means gauges going into
edges and the final gauge (the frame identity also runs through the last vertex).
We also give surjectivity for lifting the basis change. -/
theorem key_transition (h : S.Fits m l) {A : R.Alg} [PerfectRing A R.p]
    (a : (S.curb h).arr A) {x y : S.FullMat A}
    (hx : jet l x = a.left) (hy : jet l y = a.right) :
    (∃ g, signal _ g = (S.wire h).arr.app a) ∧
    ∀ g, signal _ g = (S.wire h).arr.app a →
      ∃ r : S.Race A, ((S.key h).arr.app a).actor = token m r ∧
        ∀ i, (r i).received (twistW R A (g i)) * x i =
          y i * Actors.outgoing (r i) := by
  refine ⟨exists_signal (h.pos.trans_le S.le_throttle) (wire_edge a), ?_⟩
  -- As Talon.provide (Key), specifying g.
  intro g hg
  let f := (S.curbMap h).trans (S.seatMap m)
  obtain ⟨r, hr⟩ := (aligned_of_ride h (x := x) (y := y) (g := g)
    (e := (edge _ _).src.trans (run_foot_app h _).symm)
    (by
      refine Eq.trans ((S.steer m).act_congr (b := (f.arr.app a).val.1)
        (y := (f.arr.app a).val.2) (h' := (f.arr.app a).property) hg ?_) ?_
      · rw [hx]; exact (f.src a).symm
      · rw [hy]; exact f.tgt a)).exists
  exact ⟨r, (show Talon a x y g r from ⟨hx, hy, hg, hr⟩).key_actor,
    fun i => Baton.sends_exact.mp (hr.sends i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
