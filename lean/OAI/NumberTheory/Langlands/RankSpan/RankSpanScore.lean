module

public import OAI.NumberTheory.Langlands.RankSpan
public import OAI.NumberTheory.Langlands.RankHomGrid
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# Transporting flags across a rank span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankSpan

variable {L R : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice R] [Ranked R] [CutOK R]
  (s : RankSpan L R) (F : Score2 L)

/-- Transportable square-integrable flag. -/
def Ready : Prop := F ∈ Set.range s.src.mapScore2

/-- Transport a square-integrable flag (unspecified off the ready locus). -/
def sendFlag : Score2 R :=
  s.dst.mapScore2 (Function.invFun s.src.mapScore2 F)

omit [CutOK R] in
@[simp] theorem ready_src (F : Score2 s.Mid) : s.Ready (s.src.mapScore2 F) := ⟨_, rfl⟩

@[simp] theorem sendFlag_src (F : Score2 s.Mid) :
    s.sendFlag (s.src.mapScore2 F) = s.dst.mapScore2 F := by
  have hi : Function.Injective s.src.mapScore2 := fun _ _ h =>
    Score2.ext (funext fun t => s.src_injective (congrArg (fun F : Score2 _ => F.ge t) h))
  exact congrArg s.dst.mapScore2 (Function.leftInverse_invFun hi F)

variable {s F} {G : Score2 L}

omit [CutOK R] in
theorem ready (h : ∀ t, s.Visible (F.ge t)) : s.Ready F := by
  let U : Score s.Mid :=
    { ge := fun t => s.lift (F.ge t)
      ge_eq := fun t => by
        apply s.src_injective
        simp only [s.src.map_iInf, (h _).src_lift]
        exact F.ge_eq _
      iSup_ge_eq_top := by
        apply s.src_injective
        simp only [s.src.map_iSup, (h _).src_lift, map_top, Score.iSup_ge_eq_top]
      iInf_ge_eq_bot := by
        apply s.src_injective
        simp only [s.src.map_iInf, (h _).src_lift, map_bot, Score.iInf_ge_eq_bot] }
  have eu : s.src.mapScore U = F := Score.ext (funext fun t => (h t).src_lift)
  have ul : U.L2 := by
    rw [← s.src.l2_mapScore_iff (by simp), eu]
    exact F.l2
  exact ⟨⟨U, ul⟩, Score2.toScore_injective eu⟩

omit [CutOK R] in
theorem Ready.visible (h : s.Ready F) (t : ℝ) : s.Visible (F.ge t) := by
  obtain ⟨F, rfl⟩ := h
  exact s.visible_src (F.ge t)

theorem Ready.ge (h : s.Ready F) (t : ℝ) : (s.sendFlag F).ge t = s.send (F.ge t) := by
  obtain ⟨F, rfl⟩ := h
  rw [sendFlag_src]
  exact (s.send_src (F.ge t)).symm

theorem Ready.law (h : s.Ready F) : (s.sendFlag F).law = F.law := by
  obtain ⟨F, rfl⟩ := h
  simp

theorem Ready.pair (h : s.Ready F) (h' : s.Ready G) :
    (s.sendFlag F).pair (s.sendFlag G) = F.pair G := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, rfl⟩ := h'
  simp

end OAI.NumberTheory.Langlands.RankSpan
