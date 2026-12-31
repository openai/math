module

public import OAI.NumberTheory.Langlands.GradingGrades
public import OAI.NumberTheory.Langlands.ScoreRep

/-!
Representative flags and cut sandwiches.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CutSeq

variable {I : Type*} {U : UFrame I}
variable (X : CutSeq U)

abbrev Rep := X.lim.Rep

/-- Internal cuts (possibly not exactly cuts of a score) represent limiting flag
levels up to atoms. Handy when assembling by maps which are only lattice homs in limit. -/
structure Cuts (c : ∀ i, ℝ → X.L i) (F : X.Flags) : Prop where
  lower (t : ℝ) : F.gt t ≤ X.lim (fun i => c i t)
  upper (t : ℝ) : X.lim (fun i => c i t) ≤ F.ge t

variable {X} {c : ∀ i, ℝ → X.L i} {F G : X.Flags}

theorem Rep.cuts {f : ∀ i, Score2 (X.L i)} (h : X.Rep f F) :
    X.Cuts (fun i => (f i).ge) F :=
  ⟨h.hasScore.lower, h.hasScore.upper⟩

namespace Cuts

theorem ge_eq (h : X.Cuts c F) (t : ℝ) :
    F.ge t = ⨅ s, ⨅ (_ : s < t), X.lim (fun i => c i s) := by
  apply le_antisymm
  · exact le_iInf₂ fun s hs => (F.ge_le_gt hs).trans (h.lower s)
  · rw [F.ge_eq t]
    exact iInf₂_mono fun s _ => h.upper s

theorem unique (hf : X.Cuts c F) (hg : X.Cuts c G) : F = G :=
  X.flag_ext fun t => (hf.ge_eq t).trans (hg.ge_eq t).symm


theorem sandwich (hf : X.Cuts c F) {d : ∀ i, ℝ → X.L i} (hd : X.Cuts d F)
    {s t : ℝ} (hst : s < t) :
    X.lim (fun i => c i t) ≤ X.lim (fun i => d i s) :=
  (hf.upper t).trans ((F.ge_le_gt hst).trans (hd.lower s))

theorem of_sandwich {d : ∀ i, ℝ → X.L i} (hf : X.Cuts c F)
    (hl : ∀ {s t : ℝ}, s < t → X.lim (fun i => c i t) ≤ X.lim (fun i => d i s))
    (hu : ∀ {s t : ℝ}, s < t → X.lim (fun i => d i t) ≤ X.lim (fun i => c i s)) :
    X.Cuts d F where
  lower t := by
    rw [F.gt_eq]
    exact iSup₂_le fun s h => (hf.lower s).trans (hl h)
  upper t := by
    rw [hf.ge_eq]
    exact le_iInf₂ fun _ h => hu h

theorem congr {d : ∀ i, ℝ → X.L i} (hf : X.Cuts c F)
    (e : ∀ t, X.lim (fun i => c i t) = X.lim (fun i => d i t)) :
    X.Cuts d F where
  lower t := (hf.lower t).trans (e t).le
  upper t := (e t).ge.trans (hf.upper t)

theorem map {Y : CutSeq U} (hf : X.Cuts c F) (f : X.Map Y) :
    Y.Cuts (fun i t => f.micro i (c i t)) (f.flag F) where
  lower t := by
    rw [Score.gt]
    exact iSup₂_le fun s h =>
      (f.map.monotone ((F.ge_le_gt h).trans (hf.lower t))).trans (f.map_lim _).le

  upper t := (f.map_lim _).ge.trans (f.map.monotone (hf.upper t))

theorem map_eq {Y : CutSeq U} (hf : X.Cuts c F) (f : X.Map Y)
    {d : ∀ i, ℝ → Y.L i} {G : Y.Flags} (hg : Y.Cuts d G)
    (h : ∀ t, f.map (X.lim (fun i => c i t)) = Y.lim (fun i => d i t)) :
    f.flag F = G :=
  ((hf.map f).congr (fun t => (f.map_lim _).symm.trans (h t))).unique hg

end Cuts


theorem Cuts.rep {f : ∀ i, Score2 (X.L i)} (hf : X.Cuts (fun i => (f i).ge) F)
    (h : Filter.Tendsto (fun i => (f i).pair (f i)) U.f (nhds (F.pair F))) : X.Rep f F where
  hasScore := ⟨hf.lower, hf.upper⟩
  moment := by simpa only [Pi.one_apply, one_mul]

end OAI.NumberTheory.Langlands.CutSeq

namespace OAI.NumberTheory.Langlands.GradeSeq

variable {I : Type*} {U : UFrame I}
  (X : GradeSeq U) {w v : I → PosReal}

theorem vertical_rep (w : I → PosReal) :
    (X.win w).Rep (fun i => (X.sys i).vertical (w i)) (X.vertical w) := by
  refine CutSeq.Cuts.rep ⟨fun t => (X.vertical w).gt_le_ge t, fun _ => le_rfl⟩ ?_
  simp only [vertical, GradeSys.vertical, UnitDepth.pair_self]
  exact (X.win w).tendsto_mass.div_const _

theorem grades_cuts (D : WidthDiv U w v)
    {x : ∀ i, ℝ → (X.win w).L i} {y : ∀ i, ℝ → (X.win v).L i}
    {F : (X.win w).Flags} {G : (X.win v).Flags}
    (hx : (X.win w).Cuts x F) (hy : (X.win v).Cuts y G)
    (h : ∀ t, ∀ᶠ i in U.f, ∀ a, Fits (w i) a (v i) →
      (X.sys i).layer a (v i) (x i t) = y i t) :
    X.Grades D F G := by
  refine hx.map_eq (X.gradeMap D) (hy.map ((X.win v).diagMap D.batch)) (fun t => ?_)
  refine CutSeq.Map.map_lim_of_eq _ ?_
  filter_upwards [D.eventually_eq, h t] with i hi hh
  exact funext fun j => Weight.ext (hh _ (WidthEq.fits hi j))

namespace Patch

variable {X} {Y : GradeSeq U} {H : X.Hom Y} {B : Batch U} (P : Patch H B)

theorem assembleFlag_cuts (hw : P.Full w)
    {c : ∀ i, ℝ → ((X.win w).power B).L i}
    {F : ((X.win w).power B).Flags}
    (h : ((X.win w).power B).Cuts c F) :
    (Y.win w).Cuts (fun i t => (P.atIndex i).assemble (w i) (c i t)) (P.assembleFlag w F) := by
  rw [P.assembleFlag_eq hw]
  exact h.map (P.assembleMap hw)

end OAI.NumberTheory.Langlands.GradeSeq.Patch
