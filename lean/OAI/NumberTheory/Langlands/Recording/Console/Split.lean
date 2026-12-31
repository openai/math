module

public import OAI.NumberTheory.Langlands.Recording.Tests
public import OAI.NumberTheory.Langlands.MorMetric
public import OAI.NumberTheory.Langlands.SbFactor

/-! Linear algebra in a splitting category. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [Flex C]
    {X Y U V : C}

theorem sectionOf {p : Mor X Y} (h : p.Epic) :
    ∃ s, s ≫ₐ p = aid Y := by
  obtain ⟨r,e⟩ := Flex.retract _ p.ker.incl_monic
  have k : p.ker ≤ (aid X - r ≫ₐ p.ker.incl).ker := by
    rw [Mor.le_ker_iff,Mor.seq_sub,Mor.seq_aid, ← Mor.seq_assoc,e,Mor.aid_seq,sub_self]
  obtain ⟨s,g⟩ := h.exists_desc _ k
  refine ⟨s,h.cancel.mp ?_⟩
  rw [← Mor.seq_assoc,g,Mor.sub_seq,Mor.seq_assoc,Mor.le_ker_iff.mp le_rfl]
  simp

/-- Solve a rectangle exactly at distance bounded by residual. -/
theorem solve {i : Mor U X} {p : Mor Y V} (hi : i.Monic) (hp : p.Epic)
    (t : Mor U V) (f : Mor X Y) :
    ∃ g, i ≫ₐ g ≫ₐ p = t ∧ dist f g ≤ dist (i ≫ₐ f ≫ₐ p) t := by
  obtain ⟨r,e⟩ := Flex.retract _ hi
  obtain ⟨s,h⟩ := sectionOf hp
  exact ⟨f - r ≫ₐ (i ≫ₐ f ≫ₐ p - t) ≫ₐ s,
    by rw [Mor.sub_seq,Mor.seq_sub,Mor.seq_assoc,
      Mor.seq_assoc,h,Mor.seq_aid, ← Mor.seq_assoc i r,e,Mor.aid_seq,sub_sub_cancel],
    by rw [Mor.dist_eq,sub_sub_cancel]
       exact ((len C).rk_seq_le_right ..).trans ((len C).rk_seq_le_left ..)⟩

theorem pseudo (j : Mor X X) : ∃ s : Mor X X,
    dist (s ≫ₐ j) (aid X) ≤ len C X - (len C).rk j ∧
    dist (j ≫ₐ s) (aid X) ≤ len C X - (len C).rk j := by
  obtain ⟨s,e,_⟩ := solve j.range.incl_monic j.factor_epic (aid _) 0
  have h : j ≫ₐ s ≫ₐ j = j := by
    calc
      _ = j.factor ≫ₐ (j.range.incl ≫ₐ s ≫ₐ j.factor) ≫ₐ j.range.incl := by
        simp only [Mor.seq_assoc,Mor.factor_incl]
        rw [← Mor.seq_assoc j.factor, Mor.factor_incl]
      _ = _ := by rw [e,Mor.aid_seq,Mor.factor_incl]
  refine ⟨s,?_,?_⟩
  · rw [Mor.dist_eq,le_sub_iff_add_le']
    exact (len C).rk_add_le_of_seq_zero (by rw [Mor.seq_sub,h,Mor.seq_aid,sub_self])
  · rw [Mor.dist_eq,le_sub_iff_add_le]
    exact (len C).rk_add_le_of_seq_zero (by rw [Mor.sub_seq,Mor.seq_assoc,h,Mor.aid_seq,sub_self])

end OAI.NumberTheory.Langlands.Recording.Console
