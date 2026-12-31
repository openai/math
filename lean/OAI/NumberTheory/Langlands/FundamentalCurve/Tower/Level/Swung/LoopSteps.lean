module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Swung
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EnvelopeMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Move.MatchMove
public import OAI.NumberTheory.Langlands.FundamentalCurve.LoopSong
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.NoteUnit
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trek

/-! Tuning loops by renewal, comparing via critical/radix. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  {q : LieQuotient T.K} [(lie q).CompactLaws]
  {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}
  [HaveAria] [HaveMatch] [SetupPricesAPI] [Spot B.R] [(lie q).WindowDepth]
  [HaveResidual] [TotalKit B.R]

theorem Swung.loop (hs : Swung q l) (h : l.RunSetup (T.motion q))
    {v} (hv : v ∈ t.uses) {s p} (hp : (lie q).Forte s p) (vs : some v ∈ s) :
    (lie q).LoopSong v s p := by
  intro ε he
  let m := (lie q).divDeg p
  have hm : 0 ≤ m := (hp.degree_pos ⟨_, vs⟩).le
  have d : 0 < ε / 3 := by positivity
  obtain ⟨g,tip⟩ := h.exists_tip 1
  obtain ⟨n, rad, env⟩ := ((HaveAria.radix h tip hv m d).and (hs hp tip d)).exists
  let w := (g n).mass + m
  obtain ⟨X,Y,hX,hY,sX,sY,u,src,tgt,e⟩ := env w
  obtain ⟨A,a⟩ := rad hX (w := w) le_rfl hm (by unfold w m; rw [sX]; ring)
  obtain ⟨C,c⟩ := rad hY (w := w) hm le_rfl (by rw [sY, add_zero])
  rw [← src, note_zero] at a
  rw [← tgt] at c
  have walk := (a.trans (e.move a.symm.pos)).trans c.symm
  rw [zero_add, ← sub_eq_add_neg] at walk
  rw [tune_note]
  refine (walk.mono ?_ (by linarith)).loop
  have bound := (lie q).note_le_octave vs d.le
  refine (add_le_add (add_le_add bound le_rfl) bound).trans ?_
  rw [← add_smul, ← add_smul, show ε / 3 + ε / 3 + ε / 3 = ε by ring]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
