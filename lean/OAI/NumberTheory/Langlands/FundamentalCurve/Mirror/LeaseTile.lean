module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tile.Flash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Lease

/-! Which leases are honored: tiles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {N : Ac} [Space N] [Phases] [Division] [TorsionData] [UnaryLaws]
variable {L : Type} [AddCommGroup L] {X : N}

namespace Tile

open Press

def lease (a : Tile L X) : Lease P L X where
  q := a.q
  emits x d := a.emits x d 0

structure honors (a : Tile L X) (j : Lease P L X) : Prop where
  zero : j.emits 0 0 (fun _ => aid X)
  q x : a.q x = j.q x
  emits {x d f} : j.emits x d f → a.emits x d 0 f

lemma honors_lease (a : Tile L X) : a.honors a.lease :=
  ⟨still_aid a.still_zero, fun _ => rfl, id⟩

end Tile

namespace Bank

open Press Tile

variable (W : Bank N)

def signs : Signs P N :=
  fun j => ∃ a, W.good a ∧ a.honors j

lemma signs_lease {a : Tile L X} (h : W.good a) : W.signs a.lease :=
  ⟨_, h, a.honors_lease⟩

variable [Tensor N] [SpaceTensor N] [Abel N] [Measured N] [PhaseLaws]

lemma Deep.signs_closed {W} (h : (W : Bank N).Deep) :
    Signs.Closed W.signs where
  zero hj := by obtain ⟨_, _, hj⟩ := hj; exact hj.zero
  idle L _ X := by
    refine ⟨Tile.idle L X, h.idle X, ⟨rfl, rfl⟩, fun x => still_q (idle_still ..), ?_⟩
    rintro _ _ _ ⟨rfl, rfl⟩
    exact still_aid (idle_still ..)
  pull {L K _ _ _ j} hj v := by
    obtain ⟨a, ha, hj⟩ := hj
    refine ⟨a.pre v, ha, ?_, fun x => hj.q (v x), fun hf => hj.emits hf⟩
    change j.emits (v 0) _ _
    rw [map_zero]
    exact hj.zero
  tensor ha hb := by
    obtain ⟨a, ha, hj⟩ := ha
    obtain ⟨b, hb, hk⟩ := hb
    obtain ⟨c, hp, hc⟩ := exists_pair h ha hb
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · exact ⟨_, _, _, _, hj.zero, hk.zero, rfl, by simp⟩
    · intro x; rw [hp.q, hj.q, hk.q]; rfl
    · rintro _ _ _ ⟨_, _, _, _, hf, hg, rfl, rfl⟩
      simpa using hp.emits (hj.emits hf) (hk.emits hg)


end Bank

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
