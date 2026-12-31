module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Global
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Sites CategoryTheory

variable {W k : Type} [Field k] {P : Pool W}
variable {M : Type} {m : M → Model k P} (B : Stage m)

/-- Chart characterization of global scalars. -/
structure Rigid : Prop where
  nontrivial : Nontrivial B.Chart
  scalar (a : B.Chart) : (∀ r, B.rowMap r a = a) → ∃ t : k, a = algebraMap k _ t

variable {B}

theorem Rigid.global (h : B.Rigid) : B.stack.Global := by
  refine Display.global_of_chart B.origin (fun Y => ⟨Record.Chart.toChart Y⟩) h.nontrivial ?_
  intro a ha
  refine h.scalar a (fun r => ?_)
  have e := ha (B.recordChart.step r)
  rw [B.recordChart.base_step] at e
  exact e

theorem disjoint_words (a : B.Chart) (h : ∀ r, B.rowMap r a = a) :
    ∃ s t, Disjoint s t ∧ a ∈ B.word s ∧ a ∈ B.word t := by
  obtain ⟨s,hs⟩ := a.cover
  obtain ⟨p,q,hpq⟩ := B.disjoint_columns
  refine ⟨s.map p.emb, s.map q.emb, Finset.disjoint_left.mpr ?_,
    (h p) ▸ B.rowMap_mem hs p, (h q) ▸ B.rowMap_mem hs q⟩
  intro x hx hx'
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,e⟩ := Finset.mem_map.mp hx'
  exact hpq i j e.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
