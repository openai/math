module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Studio
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stereo.Inputs
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Mix
import Mathlib.Tactic.Linarith

/-! # Hearing any portable family -/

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
variable {masks : Finset (Mask E)}

lemma raw_offers (raw : O.raw B) (ok : (masks : Set _) ⊆ O.masks)
    (n : ℕ) {ε : ℝ} (pos : 0 < ε) :
    Offers F tags clock B masks n ε := by
  obtain ⟨q,play⟩ := s.cam B raw masks ok ε pos
  refine ⟨max q 0, le_max_right ..,?_⟩
  filter_upwards [play] with t h U u
  obtain ⟨M,v,cost,cold,see⟩ := h U u
  refine Live.relax ⟨M,v,cost,?_⟩ (le_max_left ..) le_rfl
  intro D _ _ _ _ r K _ a _ use
  rw [r.tail_id]
  exact r.tuned (s.res.pure raw U u).2 s.natural (see _) a use

lemma offers (port : portable R B) (ok : (masks : Set _) ⊆ O.masks)
    (n : ℕ) {ε : ℝ} (pos : 0 < ε) :
    Offers F tags clock B masks n ε := by
  classical
  obtain ⟨δ,nn,tiny⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + (δ+δ) + n*(p*δ) ≤ ε := by
    have h : 0 < (3:ℝ) + n*p := add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) s.cost)
    exact ⟨_,div_pos pos h, by linarith only [mul_div_cancel₀ ε h.ne']⟩
  obtain ⟨A,C,raw0,raw1,cover⟩ := s.res.covers port.1 port.2 δ nn
  obtain ⟨more,q,ok',nnq,rich⟩ := s.raw_sources raw1 nn
  have mm : (↑(masks ∪ more) : Set _) ⊆ O.masks := by
    rw [Finset.coe_union]
    exact Set.union_subset ok ok'
  obtain ⟨z,nnz,play⟩ := s.raw_offers raw0 mm (n+more.card) nn
  refine ⟨z+q, add_nonneg nnz nnq, ?_⟩
  filter_upwards [play] with t play U u
  obtain ⟨V,v,W,w,g,d,e,rel,_,big⟩ := cover U u
  have := s.exactS.additive
  have post : Post g (E.S.map d) δ := ⟨by rw [← Functor.map_comp,e,Functor.map_zero],rel⟩
  refine Live.relax (Live.climb ?_ big s.toLoud nn.le) le_rfl tiny
  refine (play V v).post ?_ ?_ post (rich W w) nnq (add_nonneg nn.le nn.le)
  · exact fun _ => Or.imp (fun h => Finset.mem_union.mpr (Or.inl h)) id
  · exact fun _ h => Or.inl (Finset.mem_union.mpr (Or.inr h))

end Stereo
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
