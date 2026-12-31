module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Console
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.PressButton
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Test arrow of a console -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {X B : D} {K J : Type}

namespace Console

open CategoryTheory.Langlands

variable [Fintype J] {M : J → Layout B} (c : Console X M)


/-- Sensor per test. -/
def eye (j) : Mor (c.host ⊗ₒ B) (c.Y j ⊗ₒ (M j).D) :=
  tap (M j) ((c.item j).pack c.p c.q (c.w j))

def leg (j : J) : Mor (c.host ⊗ₒ B) (c.trunk ⊗ₒ eave M) :=
  c.eye j ≫ₐ bipro.incl _ j ⊗ₐ bipro.incl (fun h => (M h).D) j

/-- Full test arrow. -/
def panel := ∑ j, c.leg j

omit [Abel D] [Measured D] in
lemma panel_proj (j) :
    c.panel ≫ₐ bipro.proj _ j ⊗ₐ bipro.proj _ j = c.eye j := by
  rw [panel,Mor.sum_seq, Finset.sum_eq_single j]
  · rw [leg,Mor.seq_assoc,tMap_seq_tMap,bipro.incl_proj,bipro.incl_proj,tMap_aid,Mor.seq_aid]
  · intro i _ ne
    rw [leg,Mor.seq_assoc,tMap_seq_tMap,bipro.incl_proj_ne _ ne,zero_tMap,Mor.seq_zero]
  · simp


/-- Dyadic expansion supports. -/
def branch (M : J → Layout B) (j : J) : Layout B where
  Λ := (M j).Λ
  D := eave M
  r := (M j).r ≫ₐ bipro.incl (fun h => (M h).D) j
  e i := bipro.proj _ j ≫ₐ (M j).e i ≫ₐ bipro.incl (fun h => (M h).D) j

omit [Tensor D] [Abel D] [Measured D] in
lemma branch_valid {j k} (v : (M j).Valid k) : (branch M j).Valid k := by
  refine ⟨v.1, ?_, ?_⟩
  · intro i
    dsimp only [branch]
    erw [Mor.seq_assoc,Mor.seq_assoc,bipro.incl_proj_seq, ← Mor.seq_assoc ((M j).e i),
      v.2.1]
  · intro i h ne
    dsimp only [branch]
    rw [Mor.seq_assoc,Mor.seq_assoc,bipro.incl_proj_seq, ← Mor.seq_assoc ((M j).e i),
      v.2.2 _ _ ne,Mor.zero_seq,Mor.seq_zero]
    rfl

omit [Abel D] [Measured D] in
lemma leg_tap (j) :
    ∃ l : (branch M j).Λ → Mor c.host c.trunk, c.leg j = tap (branch M j) l := by
  use fun i => (c.item j).pack c.p c.q (c.w j) i ≫ₐ bipro.incl c.Y j
  rw [leg,eye,tap,tap,Mor.sum_seq]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [branch]
  rw [tMap_seq_tMap,Mor.seq_assoc,Mor.seq_assoc,bipro.incl_proj_seq]

end Console
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
