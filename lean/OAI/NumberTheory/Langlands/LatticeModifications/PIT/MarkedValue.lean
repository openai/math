module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease

/-! # Lit sheet is valuable -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply

variable {I D ι : Type} {M : Machine I}
  {s : Station I} {h : Heading D ι}

lemma Marked.toSwarm {m p} (a : Marked s m (p : Sheet M.N D))
    (pad : 0 ≤ s.pad) (w : s.F.White p.tag.width) :
    Swarm s p.tag.width p.box := by
  have n : Near s p.tag.year p.tag.width := by
    refine ⟨a.approaches.supports, a.approaches.current, a.approaches.le, ?_⟩
    intro c ε e
    apply (tendsto_pi_nhds.mp a.approaches.tendsto c).eventually_le_const
    exact (le_add_of_nonneg_right pad).trans_lt (lt_add_of_pos_right _ e)
  refine ⟨⟨⟨_, n, a.term⟩, a.allowed, a.regular.spare⟩, w, ?_⟩
  obtain ⟨t,ht⟩ := a.mass
  use t
  filter_upwards [ht,a.badge] with i u v
  refine ⟨fun _ => m i, fun j => ⟨v.1 j, v.2.1.1, v.2.2⟩, ?_⟩
  rw [← Finset.sum_mul]
  exact u

variable [AddCommGroup D]

lemma Lit.toValue {p : Sheet M.N D} (l : Lit s h p) (pad : 0 ≤ s.pad)
    (v : h.Valid s.F) : Valuable s h p :=
  let ⟨_,a⟩ := l.1
  ⟨a.toSwarm pad (v.bright l.2).1, l.2⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
