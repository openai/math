module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Crescendo
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.NoteUnit
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Lyre

/-! Crossing to full level in unary alignment. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter _root_.Topology
open scoped CompactlySupported

open _root_.MeasureTheory
open ED
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [HaveSpectrum] {L M : T.Level}

section
variable [L.CompactLaws] [M.CompactLaws]

theorem note_widen (i : L ≤ M) (v) (a) :
    L.note v a ∘ restrictCompactPt i = M.note v a := by
  funext x
  simp only [Function.comp_apply, note, label_restrictCompactPt]

theorem divDeg_widen (i : L ≤ M)
    {p : C_c(L.CompactPt, ℝ)} {q : C_c(M.CompactPt, ℝ)}
    (h : ∀ x, q x = p (restrictCompactPt i x)) : M.divDeg q = L.divDeg p := by
  rw [L.divDeg_def, M.divDeg_def]
  refine tsum_congr fun v => ?_
  rw [← map_restrictCompactPt i, integral_map (continuous_restrictCompactPt i).measurable.aemeasurable
    (show Continuous p from p.continuous).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall h)

variable [Division] {F : L.H.Bundle → M.H.Bundle} {i : L ≤ M}

theorem Crescendo.rowSong (w : Crescendo i F) {x v} {y : M.height}
    (h : L.RowSong v x) (e : x.val = y.val) : M.RowSong v y := by
  intro ε he
  obtain ⟨D,d,a,m⟩ := h ε he
  obtain ⟨D',d',f,g⟩ := w.row d
  refine ⟨D',d',(g x y e).symm.le.trans a,?_⟩
  have t := w.walk m
  rw [note_widen, note_widen] at t
  have n : ‖x‖ = ‖y‖ := congrArg norm e
  rw [← n,f,f]
  exact t

theorem Crescendo.loopSong (w : Crescendo i F) {p v s} {q : C_c(M.CompactPt, ℝ)}
    (h : L.LoopSong v s p) (e : ∀ x, q x = p (restrictCompactPt i x)) :
    M.LoopSong v s q := by
  intro ε he
  obtain ⟨A,m⟩ := h ε he
  have t := w.walk m
  have r : ⇑(L.tune v p) ∘ restrictCompactPt i = ⇑(M.tune v q) := by
    rw [tune_note, tune_note, divDeg_widen i e, ← note_widen i v]
    funext x
    simp only [Function.comp_apply, Pi.sub_apply, e]
  have z : (ε • (L.octave s : L.CompactPt → ℝ)) ∘ restrictCompactPt i =
      ε • (M.octave s : M.CompactPt → ℝ) := by
    funext x
    simp only [Function.comp_apply, Pi.smul_apply, octave_apply, label_restrictCompactPt]
  rw [r,z] at t
  exact ⟨_,t⟩

end

theorem songs_of_lie [Division] [SecondCountableTopology T.K] [∀ L : T.Level, L.CompactLaws]
    [HaveLieRow] [HaveLieLoop] (h : T.CoherentHeight)
    (w : ∀ q : LieQuotient T.K, ∃ F, Crescendo (le_full (lie q)) F)
    (L : T.Level) (v : Nat.Primes) : L.Songs v := by
  cases L with
  | lie q => exact songs_lie q v
  | full =>
    constructor
    · apply h.dense.mono
      rintro x ⟨q,hx⟩
      obtain ⟨F,g⟩ := w q
      exact g.rowSong (HaveLieRow.song q v ⟨x.val,hx⟩) rfl
    · intro s p hv hp ε he
      obtain ⟨q,f,u,hf,hu,b,e⟩ := hp.lyre he
      obtain ⟨F,g⟩ := w q
      exact ⟨f,hf,b,g.loopSong (HaveLieLoop.song q hv hu) e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
