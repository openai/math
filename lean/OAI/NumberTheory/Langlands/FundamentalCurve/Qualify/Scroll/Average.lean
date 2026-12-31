module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Feed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Shift
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.ControlProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Visible

/-!
# The fiber formula
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll

open Combinatorics.Langlands MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open JetLaw _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable (v : Sight B.P D)
variable (t : ℝ) (a : Sample B.P Unit) {A : B.R.N}
variable (x : Multiplicative ℝ) (b : ℝ)

/-- Read the cover in the canonical moving window. -/
def projector (s : Stage B D C) (v : Sight B.P D) (x : Multiplicative ℝ) : Chart D v.γ :=
  ⟨fun n => (x,1) * v.θ⁻¹ * tauBack n,
    .inr (scale_back_lim _), s.cover, v.good⟩

include s in
theorem x_jet (Y : NC A) (h : Member D A Y) :
    (fun k => xrow v x b k (.jet Y h)) =
      fun k => (projector s v x).atWin b A (turn D A (kLift k) Y) := by
  funext k
  simp only [xrow, Leaf.ext, Sight.probe, Probe.window, Chart.atWin, projector,
    ← turn_mul, ← mul_assoc]
  rw [show kLift k * (x,1) = (x,k) from Prod.ext (one_mul _) (mul_one _)]

variable (read : ReadsAll B) (act : a.Action)
variable (clock : v.θ.1 = Multiplicative.ofAdd v.γ.time)
include read act clock

theorem y_jet (Y : NC A) (h : Member D A Y) :
    yrow s v t a x b (.jet Y h) =
      (projector s v x).atWin b _ (s.corr t A Y) := by
  have e : v.γ.theta a = TimeGroup.scalar v.θ :=
    Prod.ext clock.symm (Subsingleton.elim ..)
  have m := s.scalar t h
  simp only [yrow, feed, Input.localProbe, Input.probe, Probe.window, Chart.atWin, projector,
    e, m.turn_scalar s.cover, read.blind_turn act m]
  rfl

variable [GermAPI]

theorem leaf (i : Leaf D A Unit) :
    let f := fun k => xrow v x b k i
    Micro (row s t (projector s v x) b A)
      f (yrow s v t a x b i) ∧
      ∀ k, rk (f k) = rk (yrow s v t a x b i) := by
  cases i with
  | jet Y h =>
    rw [x_jet s, y_jet s v t a x b read act clock]
    exact ⟨moving s t _ _ h, moving_rank s t _ _ h⟩
  | fixed X =>
    simp only [xrow, Leaf.ext, Sight.probe, yrow, feed, Input.localProbe, Input.probe, Probe.window]
    unfold wl
    erw [← v.good.left_bar (B.R.ofN A) (B.R.ofN C) b (fun _ => X)]
    exact ⟨flat s t _ _ A _, fun _ => flat_rank s ..⟩
  | step g =>
    let d := g (x,()) * scale (x,())
    have ex (k) : xrow v x b k (.step (A := A) g) = v.γ.mark (B.R.ofN A) b d :=
      Probe.window_mark _ _ _
    have ey : yrow s v t a x b (.step (A := A) g) =
        v.γ.left (B.R.ofN A) (B.R.ofN C) b (v.γ.mark _ b d) :=
      (Probe.window_mark _ _ _).trans ((GermCylinderAPI.cyl_left ..).map_mark b d).symm
    simp only [ex, ey]
    exact ⟨flat s t _ _ _ _, fun k => flat_rank s ..⟩

theorem average (e : SeedExpr D A) :
    gap ⊤ (e.eval (yrow s v t a x b)) =
      ∫ k, gap ⊤ (v.atDepth b (x,k) (ext e)) ∂haarProb G := by
  unfold ext Sight.atDepth
  simp_rw [LatExpr.eval_map]
  have l := fun i : Leaf D A Unit => leaf s v t a x b read act clock i
  refine (fiber s t (projector s v x) b A).average_gap (xrow v x b) _
    (fun i => (l i).1) ?_ (fun k i => (l i).2 k) e
  have r := flat_rank s (γ := v.γ) b A ⊤
  rw [(GermCylinderAPI.cyl_left ..).top] at r
  exact r.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll
