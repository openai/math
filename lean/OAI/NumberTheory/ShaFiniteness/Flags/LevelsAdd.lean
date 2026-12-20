module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
public import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

/-!
# Cut of a cone sum when one input is simple
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Topology Filter

variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X] {g : Levels} {x : X}

omit [ScoreTheory X] in
lemma Levels.Supports.exists_eq (p : g.Supports x) (t : ℝ) :
    cut x t = ⊥ ∨ ∃ i, t ≤ g i ∧ cut x t = cut x (g i) := by
  cases t using g.cases with
  | lo h => exact .inr ⟨0,h,(p.lo h).trans (p.lo le_rfl).symm⟩
  | gap i l r => exact .inr ⟨_,r,p.gap i l r⟩
  | hi h => exact .inl (p.hi h)

lemma Levels.Supports.cut_cadd (p : g.Supports x) (y : X) (t : ℝ) :
    cut (cadd x y) t = ⨆ i, cut x (g i) ⊓ cut y (t - g i) := by
  refine le_antisymm ?_ (iSup_le fun i => by simpa using inf_le_cut_cadd x y (g i) (t - g i))
  let f s i := cut x (g i) ⊓ cut y (s - g i)
  have h : Tendsto (fun s => ⨆ i, f s i) (𝓝[<] t) (𝓝 (⨆ i, f t i)) := by
    simp_rw [← Finset.sup_univ_eq_iSup]
    refine Tendsto.finset_sup_nhds_apply fun i _ => tendsto_const_nhds.inf_nhds ?_
    have e : Tendsto (fun s => s - g i) (𝓝[<] t) (𝓝[≤] (t - g i)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const _),
         eventually_mem_nhdsWithin.mono fun s h => sub_le_sub_right (show s < t from h).le (g i)⟩
    exact Tendsto.comp ((isFil_cut y).left _) e
  apply ge_of_tendsto h
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  refine (cut_cadd_le x y hs).trans (iSup_le fun a => ?_)
  rcases p.exists_eq a with e | ⟨i,h,e⟩
  · simp [e]
  · exact le_iSup_of_le i (inf_le_inf e.le (antitone_cut y (sub_le_sub_left h _)))

lemma Simple.rec_cut_cadd (p : Simple x) (y : X) (t : ℝ) (P : Obj X → Prop)
    (term : ∀ a, P (cut x a ⊓ cut y (t - a))) (sup : ∀ a b, P a → P b → P (a ⊔ b)) :
    P (cut (cadd x y) t) := by
  obtain ⟨g,p⟩ := p.levels
  rw [p.cut_cadd, ← Finset.sup_univ_eq_iSup, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.sup'_induction _ _ (fun _ h _ => sup _ _ h) (fun _ _ => term _)

end OAI.NumberTheory.ShaFiniteness
