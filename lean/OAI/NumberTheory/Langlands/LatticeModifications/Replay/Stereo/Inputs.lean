module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Studio
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.ReceiveFull
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Capacity

/-! # Uniform sources of incoming notes -/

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

lemma raw_sources (raw : O.raw B) {δ : ℝ} (pos : 0 < δ) :
    Sources O F B δ := by
  obtain ⟨masks,ok,inc⟩ := s.res.incoming raw δ pos
  obtain ⟨t,b⟩ := s.res.bound raw
  let q := ∑ _ : masks, p * t / lengthR R F.B
  refine ⟨masks,max q 0,ok,le_max_right ..,fun U h => ?_⟩
  obtain ⟨cold,good⟩ := s.res.pure raw U h
  refine ⟨fun i => notes cold i,fun i => rfl,?_⟩
  intro D _ _ _ _ r
  refine ⟨le_trans ?_ (le_max_left ..),r.full_of_inc (inc U h) cold good⟩
  exact Finset.sum_le_sum fun _ _ => s.toLoud.left r s.positive _ (b U h)

lemma sources (port : portable R B) {δ : ℝ} (pos : 0 < δ) :
    Sources O F B δ := by
  obtain ⟨B₀,_,raw,_,cover⟩ := s.res.covers port.1 port.2 _ (half_pos pos)
  obtain ⟨masks,q,ok,nn,rich⟩ := s.raw_sources raw (half_pos pos)
  refine ⟨masks,q,ok,nn,fun U h => ?_⟩
  obtain ⟨V,v,_,_,_,d,_,_,big,_⟩ := cover U h
  obtain ⟨a,m,w⟩ := rich V v
  refine ⟨fun i => (a i).pass (R.γ.map d),m,?_⟩
  intro D _ _ _ _ r
  refine ⟨(w r).1,?_⟩
  simpa using r.full_pass d (w r).2 big

end Stereo
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
