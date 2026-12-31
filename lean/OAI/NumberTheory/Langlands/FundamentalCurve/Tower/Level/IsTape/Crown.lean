module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI

import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open ArithmeticIntersections Jet Filter Set

private theorem bound {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    {D : Profile G → Prop} (d : Profile.Pleat D)
    {K : Set (TimeGroup G)} (h : IsCompact K) {t : ℝ} (pos : 0 < t) :
    ∃ g, D g ∧ ∀ x ∈ K, t ≤ g x := by
  refine h.induction_on ⟨0, d.zero, by simp⟩ ?_ ?_ ?_
  · rintro _ _ sub ⟨g,hg,b⟩
    exact ⟨g,hg,fun x hx => b x (sub hx)⟩
  · rintro _ _ ⟨g,hg,b⟩ ⟨k,hk,c⟩
    refine ⟨g ⊔ k, d.sup hg hk, fun x hx => ?_⟩
    rw [Profile.sup_apply]
    exact hx.elim (fun h => le_sup_of_le_left (b x h))
      (fun h => le_sup_of_le_right (c x h))
  · intro x _
    obtain ⟨g,hg,_,_,eq⟩ := d.clip x _ univ_mem t pos
    exact ⟨{y | g y = t}, mem_nhdsWithin_of_mem_nhds eq, g,hg, fun _ h => le_of_eq h.symm⟩

variable [JetLevelAPI]
  {B : Base} [B.Valid] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
variable {L : T.Level} {r : ℝ} {t : Tape B.P r}
theorem crown {l : t.Label L.K} (h : L.IsTape l)
    (f : Profile L.K) (hf : l.Regular f) (lf : LowerSemicontinuous f.toFun) :
    ∃ g, f ≤ g ∧ Firm l g ∧ LowerSemicontinuous g.toFun := by
  cases L with
  | lie q => exact ⟨f, le_rfl, h.firm hf, lf⟩
  | full =>
    let q : LieQuotient T.K := ⊥
    have low := (h.lie q).jetSetup
    have d := low.separation.pleat low.tape low.label
    let π := TimeGroup.map q.proj
    have hk : IsCompact (π '' tsupport f.toFun) :=
      f.isSignal.hasCompactSupport.image π.continuous
    obtain ⟨c,pos,b⟩ := f.isSignal.bdd_pos
    obtain ⟨g,⟨rg,lg⟩,bg⟩ := bound d hk pos
    refine ⟨g.pull q.proj, ?_, h.firm_pull_lie rg, lg.comp π.continuous⟩
    intro x
    by_cases e : f x = 0
    · exact e.le.trans (g.nonneg_apply _)
    · exact (le_trans (le_abs_self (f x)) (b x)).trans
        (bg (π x) (mem_image_of_mem _ (subset_tsupport f.toFun e)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
