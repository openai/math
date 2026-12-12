module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Section
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.DR
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.PeriodPair
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Capture
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Ring

/-!
# Expressing KZ periods via Cells, assuming the formula on each simplex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Cell AlgebraicGeometry

/-- The integration computation needed for our KZ reduction.
Here `h` supplies the Betti cycle. -/
class SimplexPeriod : Prop where
  eq {d : ℕ} {l : Leaf d} (h : l.Good) (s : ℚ →+* ℂ) :
    h.periodFunctional (Sp.pt s) ℂ (l.p.diagram.cell.period s 0 (l.p.fClass l.row)) =
      l.simplexIntegral

variable [SimplexPeriod] [HBFinite]

lemma Leaf.Good.periodPair {d : ℕ} {l : Leaf d} (h : l.Good) (s : ℚ →+* ℂ) :
    l.p.diagram.cell.periodPair s 0 (l.p.fClass l.row) (h.periodFunctional (Sp.pt s) ℚ) =
      l.simplexIntegral := by
  rw [Cell.periodPair, complexDual_eq _ (ψ := h.periodFunctional (Sp.pt s) ℂ), SimplexPeriod.eq]
  intro x
  have e := h.periodFunctional_post (Sp.pt s) (algebraMap ℚ ℂ).toAddMonoidHom x
  exact e

omit [SimplexPeriod] [HBFinite] in
lemma Eqns.suitable {d m : ℕ} (p : Eqns d m) : KZ.Suitable d p.diagram.cell where
  affine := p.diagram_affine
  dimension i := ⟨i.1, p.diagram_dimension i, rfl, p.diagram_smooth i⟩

theorem assemblyStepCellCapture [Frames.PeriodBC] [Frames.Existence] [Geo.SA.QE] :
    KZ.CellCapture where
  capture s _ _ hx M h := by
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨k, l, -, hl, eq⟩ := cube_expression p.sa_total (p.valid_total.mp hp).2
    rw [← p.integral_total, eq, Complex.ofReal_sum]
    apply Submodule.sum_mem
    intro i _
    rw [Leaf.integral_eq_sum_simplex (hl i), Complex.ofReal_sum]
    apply Submodule.sum_mem
    intro e _
    have he := ((hl i).permute e).good
    let q := ((l i).permute e).p
    obtain ⟨n, ⟨r⟩⟩ := q.diagram.cell.exists_frames s 0
    rw [← he.periodPair s, r.periodPair_eq]
    have hq := h q.diagram.cell q.suitable n r
    have hs (x) : s x = (x : ℂ) := by simp
    simp_rw [hs, ← Rat.smul_def]
    exact M.sum_mem (fun b _ => M.smul_mem _ (M.sum_mem (fun a _ => M.smul_mem _ (hq a b))))

end OAI.NumberTheory.Transcendence.Rect
