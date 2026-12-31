module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.End

import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Strip
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete

/-! Zooming at a picker. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter Pane
open scoped Topology

variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

lemma Scope.tendsto_scan (s : Scope μ Ω) (k : s.R.Pick) :
    Tendsto (fun t => (t.1,s.mask k t)) s.R.U.f (scan μ Ω) := by
  intro u h
  change ∀ᶠ z in scan μ Ω, z ∈ u at h
  refine s.N.eventually_prod.mpr (s.late ?_)
  exact ((scan_iff μ Ω).mp h).mono fun n hn =>
    ((s.fine n).eventually ((Mask.eventually_bits Ω).mp
      (Mask.eventually_lit.mp hn))).mono fun _ hp => hp _ (s.cell_mem _) (s.cell_pos _)

variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}

namespace Prism

variable {p : Prism A d} {j : ℚ} {q : ℕ → Grid} {c : Clock}

lemma pickPlays_of_scan (hq : c.Timed j q) {r}
    (h : Plays (scan μ Ω) (fun _ => p.M) (fun z => (q z.1).strip (p.L z.2))
      (fun z => μ z.2) r) (s : Scope μ Ω) (k : s.R.Pick) :
    p.PickPlays c s j k := by
  have key : ∀ᶠ t in s.R.U.f,
      (q t.1).strip (p.L (s.mask k t)) = p.edge c j (s.mask k t) t.1 := by
    filter_upwards [s.season.eventually hq.ask, s.season.eventually hq.pins]
      with t e b
    ext x : 1
    rw [Grid.strip, edge, e,b.2]
  refine ⟨r,?_⟩
  refine ⟨⟨fun x y e => ?_⟩, Eventually.of_forall fun _ => s.cell_pos _, fun x y e => ?_⟩
  · filter_upwards [(s.tendsto_scan k).eventually (h.chop x y e), key] with t ht eq
    rwa [← eq]
  · refine ((h.lengths x y e).comp (s.tendsto_scan k)).congr' ?_
    exact key.mono fun t eq => by dsimp; rw [eq]

lemma Ready.pickPlays (h : p.Ready μ j) (hq : c.Timed j q)
    (s : Scope μ Ω) (k : s.R.Pick) : p.PickPlays c s j k := by
  obtain ⟨_,ok,v⟩ := h.view
  exact pickPlays_of_scan hq (v.strip_plays ok Ω hq.zoom) s k

def EndGap (p : Prism A d) (s : Scope μ Ω) (q : ℕ → Grid) (k : s.R.Pick) (x : ℝ) :=
  Tendsto (fun t : s.R.T =>
    gap ((q t.1).strip (p.L (s.mask k t)) x)
      ((q t.1).last p.M (p.L (s.mask k t)) x) / μ (s.mask k t)) s.R.U.f (𝓝 0)

omit [Serre.Available] in
private lemma via (f : ℕ → A → ℝ)
    (s : Scope μ Ω) (k : s.R.Pick)
    (h : Tendsto (fun t => f t.1 t.2) (scan μ Ω) (𝓝 0)) :
    Tendsto (fun t : s.R.T => f t.1 (s.mask k t)) s.R.U.f (𝓝 0) :=
  h.comp (s.tendsto_scan k)

lemma Ready.endGap [g.U.CI] (h : p.Ready μ j) (z : Zoom j q)
    (s : Scope μ Ω) (k : s.R.Pick) {x} (hx : 0 ≤ x) :
    p.EndGap s q k x := by
  obtain ⟨_,ok,v⟩ := h.view
  exact via (fun n m => gap ((q n).strip (p.L m) x) ((q n).last p.M (p.L m) x) / μ m)
    s k (v.end_gap ok z Ω hx)

lemma Ready.pickGap_zero [g.U.CI] (h : p.Ready μ j) (z : Zoom j q)
    (s : Scope μ Ω) (k : s.R.Pick) : p.PickGap s q k 0 :=
  h.endGap z s k le_rfl

end Prism
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
