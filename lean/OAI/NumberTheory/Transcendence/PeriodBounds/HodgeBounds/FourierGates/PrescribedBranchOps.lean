module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierActionProof

/-!
# Limiting phases of a sample with a chosen branch
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel Window

variable {ι : Type} {K : Type} [Field K] (a : PrescribedBranch K) (w : Board ι)
variable (u : Ultrafilter ι) (ω : Circle)

lemma ang_tendsto {θ : Spin} {t : ι → Spin} (h : Tendsto t u (𝓝 θ))
    (l : ∀ i, w.all i) (j : ∀ i : ι, a.array i) :
    Tendsto (fun i => a.ang w ω (t i) i (l i) (j i)) u
      (𝓝 (a.angLim w u ω θ l j)) :=
  h.mul (u.map _).le_nhds_lim

lemma angLim_true (θ : Spin) (l : ∀ i, w.all i) (j : ∀ i : ι, a.array i) :
    a.angLim w u ω θ l j true =
      θ true * limUnder (u : Filter ι) (fun i => sample (l i)) :=
  tendsto_nhds_unique
    (tendsto_pi_nhds.mp (a.ang_tendsto w u ω (θ := θ) tendsto_const_nhds l j) true)
    (tendsto_const_nhds.mul (u.map _).le_nhds_lim)

lemma angLim_reorder {ω ω' : Circle} {θ θ' : Spin}
    (hω : IsPrimitiveRoot (ω : ℂ) a.d) (hω' : IsPrimitiveRoot (ω' : ℂ) a.d)
    (hs : θ true = θ' true) (hw : θ false ^ a.d.val = θ' false ^ a.d.val) :
    ∃ p : Equiv.Perm (Fin a.d),
      ∀ l j, a.angLim w u ω θ l (fun i => p (j i)) = a.angLim w u ω' θ' l j := by
  obtain ⟨p,hp⟩ := Pump.reorder_branch hω hω' (x := θ false) (y := θ' false)
    (by simp only [← Circle.coe_pow, hw])
  refine ⟨p, fun l j =>
    tendsto_nhds_unique (a.ang_tendsto w u ω tendsto_const_nhds l (fun i => p (j i))) ?_⟩
  refine (a.ang_tendsto w u ω' tendsto_const_nhds l j).congr (fun i => ?_)
  funext t
  cases t
  · apply Circle.ext
    simpa [ang,bead] using (hp (j i)).symm
  · simp [ang,bead,hs]

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch
