module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Tuning
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ChromaticProof
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.Forward

/-!
# Recovering optical distance on a dense set (proof)

Uses and adapts `Skip.{Scope,Forward}` (strike grid, reverse
direction, and extending through stripping).
Now for grid choice and gauge we reuse `ComplexGrading`, which
superseded the mesh argument from an earlier version of
this file (also the version intended in its credit).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice VolumeComparison Set

private lemma left_of {X : Type*} [Lattice X] [Book X]
    {x y : X} {B t : ℝ} (h : Strip x y B) (ht : t ≤ -B) :
    call x y t = call x y (-B) - B - t := by
  have h' : Strip x y (-t) := h.mono (by linarith)
  have r := reverse_call_strip h (t := -t)
  rw [(strip_iff.mp h').1, neg_neg] at r
  linarith

private lemma rescale {a b R d : ℝ} (h : 0 < R) :
    |a/R - b/R| ≤ d ↔ |a-b| ≤ d * R := by
  rw [← sub_div, abs_div, abs_of_pos h, div_le_iff₀ h]

theorem tuning : Tuning where
  sufficient M ε S hM he hs := by
    obtain ⟨s,δ,k,d,g⟩ := chromatic.compare S (by positivity) he hs
    refine ⟨s,δ,k,d,?_⟩
    intro _ K ι _ a w X F F' o p R hR ol pl ofc pfc same
    have u : Strip o.I o.ref (2*M*R) := ofc.strip.mono (by linarith only [ol])
    have v : Strip p.I p.ref (2*M*R) := pfc.strip.mono (by linarith only [pl])
    have close : Color.Close (2*M) ε (o.color R) (p.color R) := by
      refine g _ _ (chromatic.fixed o _ _ hR ol ofc) (chromatic.fixed p _ _ hR pl pfc) ?_
      intro x hx
      simp only [Optic.color, neg_mul, rescale hR]
      have hp : (0:ℝ) < w.P := Nat.cast_pos.mpr (NeZero.pos _)
      have k := (rescale hp).mp (same x hx)
      rwa [mul_assoc, div_mul_cancel₀ _ hp.ne'] at k
    have inside t (ht : t ∈ Icc (-(2*M*R)) (2*M*R)) :
        |call o.I o.ref t - call p.I p.ref t| ≤ ε * R := by
      have h := close.calls (t/R) ⟨(le_div_iff₀ hR).mpr (by rw [neg_mul]; exact ht.1),
        (div_le_iff₀ hR).mpr ht.2⟩
      rwa [show t = (t/R)*R from (div_mul_cancel₀ _ hR.ne').symm, ← rescale hR]
    have all t : |call o.I o.ref t - call p.I p.ref t| ≤ ε * R := by
      rcases le_total (2*M*R) t with hi | hi
      · rw [(strip_iff.mp (u.mono hi)).2, (strip_iff.mp (v.mono hi)).2, sub_self, abs_zero]
        positivity
      rcases le_total (-(2*M*R)) t with lo | lo
      · exact inside t ⟨lo,hi⟩
      rw [left_of u lo, left_of v lo, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact inside _ ⟨le_rfl,neg_le_self (by positivity)⟩
    exact ⟨(rescale hR).mp close.gauge,all⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
