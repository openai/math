module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Expressions
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellProduct

/-! # Evaluating expressions in mode coordinates (§K5)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Circuit Window Filter

variable [Sound] [HasCellAction] [HasInterchange]

private theorem repeatVac_play {W : Env ℕ} {X : ThermalReg W.thermalScale}
    (d : ℕ → ℕ) [∀ b, NeZero (d b)] {y : Cell W X}
    {L : ∀ b, Layout ℝ (X b)}
    (h : y.Play (fun b => .pulse (L b))) :
    (repeatVac d y).Play (fun b => .pulse (array (d b) (L b))) := by
  rw [repeatVac, Cell.pack_eq_tensor]
  refine Cell.Play.prod_pulse (L := fun _ => .atom 0 _) ?_ h
  simp only [← Gen.wire_pulse]
  exact Cell.play_cellO ..

theorem ModeExpr.tuned {p : Plan} {f : SelectedScales p} {w : Waist p} {X : Rack}
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {d : ℕ → ℕ → ℕ} [∀ n b, NeZero (d n b)]
    {x : On f (Modes X d)}
    (hx : ModeExpr f w X r d x) :
    Tuned f (Modes X d).dim _ (DistanceTest.unroll X r d) x := by
  induction hx with
  | sup _ _ h k => exact h.sup k
  | inf _ _ h k => exact h.inf k
  | shift _ _ h => exact h.raised _
  | congr _ e h => exact h.congr e
  | wire x L g hs hu h =>
    intro t
    obtain ⟨_,_,_,hc,hg⟩ := hu
    have ha := Funded.dress p X d t r L g hs.rad hs.count hc
      (hg.mono fun _ hn => hn.mono fun _ hb => ⟨_,hb.1⟩)
    refine ⟨_,ha,?_⟩
    filter_upwards [h] with i hi s
    obtain ⟨y,hy,hp⟩ := hi s
    rw [← hp.push, Lat.rescale_self, ← (repeatVac_play (d _) hy).lat]
    exact Decode.dress (X (f.n i)) (d _) (L _) (g _)
      (fun b => Pairing.PolyGate.conj (f.σ i s b) (g _ b)) _ t _ (hr _)
      (by intros; simp [Pairing.PolyGate.conj_val]) _ (fun _ => rfl)

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
