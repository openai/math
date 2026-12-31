module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dew
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Loan

/-! Bounded tests. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac Topology

variable {I : Type} {s : Station I} {x : Qty} {A Y : I → Tokens} {μ ν : I → Marker}

/-- Drop gating. -/
private abbrev clearAir (s : Station I) : Station I where
  U := s.U
  K := s.K
  s := s.s
  F := s.F

private lemma thaw (b : Bud s x Y μ) : Mark (clearAir s) x Y μ where
  white := b.white
  width := Near.from_approach b.width le_rfl
  allowed := b.allowed
  marked := b.marked
  gate := .of_forall fun _ _ => Nat.zero_le _
  trim := trivial

public lemma bud_chill (b : Bud s x Y μ) : s.Subzero Y μ :=
  (thaw b).subzero

public lemma bud_pools {x : ℕ → Qty} {B : ℕ → I → Tokens} {m : ℕ → I → Marker}
    (h : ∀ n, Bud s (x n) (B n) (m n))
    (t : Tendsto x atTop (𝓝 0)) (d : ℝ) (v : 0 < d) :
    ∀ᶠ n in atTop, Pool s (m n) (B n) d :=
  pool_shrinking (s := clearAir s) (.of_forall fun n => ⟨thaw (h n), (h n).width.tendsto⟩) t d v

public lemma chill_union (a : s.Subzero A μ) (y : s.Subzero Y ν) (f : Fits s A μ Y) :
    s.Subzero (fun i => A i ∪ Y i) μ := by
  obtain ⟨R,a⟩ := a
  obtain ⟨d,y⟩ := y
  refine ⟨R+d,?_⟩
  filter_upwards [a,y,f.disj,f.before] with i a y
  exact a.union y.toBox

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
