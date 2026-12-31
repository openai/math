module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic

/-! The constant path. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {L : Type} [AddCommGroup L] [Phases]
variable [Division] [TorsionData] [UnaryLaws]
variable {d : ℤ} {u : P} {f : P → K0} (hf : f ∈ code d u)

include hf

lemma Badge.seed_zero (b : Badge L) (r) : f ∈ (b.track 0 d u).code r := by
  show f ∈ b.scroll _ _ _ (origin r)
  rw [b.mem_scroll]
  simpa [q,deg,tw,twist,path,along,mul_comm,Pi.smul_def] using
    (code d u).smul_mem (b.c (origin r)) hf

variable {C : Ac.{0}} [Space C] [Abel C] {X : C}

lemma Tile.roll_zero (t : Tile L X) (y : El X) :
    (fun s => f s • y) ∈ t.roll 0 d u := by
  have h := t.weave.ok (fun r => ⟨_,t.badge.seed_zero hf r⟩) y
  convert h using 2
  rename_i s
  rw [t.act_def]
  change _ = (t.move 0 s (fun _ => f s)) y
  simp [move,Badge.adr,Grid.move,show (fun _ : t.badge.Ids => f s) = f s • 1 by ext; simp]

lemma Mosaic.zero_scalar (a : Mosaic L X) (y : El X) :
    (fun s => f s • y) ∈ a.curve 0 d u := by
  rw [a.mem_curve]; intro i; simp only [Space.map_smul]
  exact (a.tile i).roll_zero hf _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
