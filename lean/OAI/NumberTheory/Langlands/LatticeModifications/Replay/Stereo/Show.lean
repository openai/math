module

import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stereo.Inputs
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Line
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stereo.Output
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Mix
import Mathlib.Tactic.Linarith

/-! # Tuning PP tests after the short sweep, before trial -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


open Filter
variable {O : Ore E} {tags : ℕ → Tags E.S} {clock : ℕ → ℕ} {p : ℝ}
variable {B : Set (R.X 1).Act}

namespace Stereo

variable (s : Stereo O F tags clock p)
include s

lemma score
    {bw bu bv : Set (R.X 1).Act} (w : portable R bw) (u : portable R bu) (v : portable R bv)
    (n : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ q : ℝ, ∀ᶠ t in atTop, ∀ W ∈ bw, ∀ U ∈ bu, ∀ V ∈ bv, ∀
      (A : Blend R) (g : Prism R (E.L.obj A.val)),
      Printed R E (tags t) A g W U V (ε/3) →
      Music F g n (bits (clock t)) q ε := by
  obtain ⟨masks,q,ok,nq,rich⟩ := s.sources v (show 0 < ε/3 by linarith)
  obtain ⟨x,_,one⟩ := s.offers w ok 1 pos
  obtain ⟨y,_,two⟩ := s.offers u ok (n+n+masks.card) (show 0 < ε/3 by linarith)
  refine ⟨max x (y+q),?_⟩
  filter_upwards [one,two] with t source matchU W wm U um V vm A g pr
  obtain ⟨l,e⟩ := pr.zero
  obtain ⟨d,N,i,c,h,m,ord,sign⟩ := pr.sign
  choose a b hb rel using fun (s : ↥g.code) => sign s.1 s.2
  let w : Pitch E A W := ⟨l,𝟙 E.S⟩
  refine ⟨W,U,N,c,w,(fun s => ⟨a s, b s⟩),?_,⟨i,m,?_⟩,?_,?_⟩
  · simpa [ExactBeat, Note.span, Pitch.note, w] using e
  · intro s
    simpa only [Pitch.note,Note.span,Category.assoc] using
      (rel s).trans (show ε/3 ≤ ε by linarith)
  · obtain ⟨M,valid,bd,test⟩ := (source W wm).relax (le_max_left x (y+q)) le_rfl
    refine ⟨M,valid,bd,fun r _ _ a cnt use =>
      test r a cnt (fun j => Or.inr (Or.inl (use j)))⟩
  · have k : Post d c (ε/3) := ⟨h,ord⟩
    refine Live.relax ((matchU U um).post ?_ (fun _ h => Or.inl h) k (rich V vm) nq (by linarith))
      (le_max_right ..) (by linarith)
    rintro _ ⟨s,rfl⟩
    exact Or.inr (hb s)

end Stereo
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
