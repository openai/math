module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate

/-! Reset empty sectors. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}



namespace Mantle
variable {L : Type} [AddCommGroup L] [PhaseLaws] [TorsionLaws] [Random.API]

lemma degree_congr (a b : Mantle L s)
    (h : ∀ i, 0 < rk (s.sector i) → a.tile i = b.tile i) :
    a.room.degree = b.room.degree := by
  have rlen i : rk (s.sector i) = len C (a.room.piece i) := by
    rw [← a.sector]; exact a.room.rk_sector _
  have f i (hi : 0 < len C (a.room.piece i)) :
      a.room.tile i = b.room.tile i :=
    congrArg (fun t => t.map _ (s.linear i)) (h i ((rlen i).symm ▸ hi))
  funext x
  have top : a.room.total x = b.room.total x :=
    Finset.sum_congr rfl (fun i _ => by
      change _ = _ * len C (a.room.piece i)
      rcases ((len C).nonneg (a.room.piece i)).eq_or_lt with hi|hi
      · rw [← hi,mul_zero,mul_zero]
      · rw [f i hi])
  have hc : (b.room.ribbon x).Covered (a.room.ribbon x) 1 := by
    intro d u g hg
    simp only [one_pow,Int.cast_one,one_mul]
    refine a.room.mem_curve.mpr (fun i => ?_)
    rcases ((len C).nonneg (a.room.piece i)).eq_or_lt with hi|hi
    · have hz (y : El (a.room.piece i)) : y = 0 := by
        simpa using congrArg (fun m => m y) (len_faithful C _ hi.symm)
      simp [hz]
      exact Tape.zero_mem _
    · rw [f i hi]
      exact b.room.proj hg i
  ext z
  simpa [Mosaic.degree] using hc.degree (b.room.full x) (by simpa [top] using a.room.full x) z


lemma trim {a : Mantle L s} (ha : a.Backed W)
    (h : ∀ i, 0 < rk (s.sector i) → ∀ p, (a.tile i).q p = 0) :
    ∃ b : Mantle L s, b.Backed W ∧ b.Iso ∧ b.room.degree = a.room.degree := by
  let w i : L →+ L := if 0 < rk (s.sector i) then AddMonoidHom.id _ else 0
  let b : Mantle L s := ⟨a.valid,fun i => (a.tile i).pre (w i)⟩
  refine ⟨b,fun _ => ha _,?_, b.degree_congr a (fun i hi => ?_)⟩
  · intro i p
    change (a.tile i).q (w i p) = 0
    by_cases hi : 0 < rk (s.sector i)
    · exact h _ hi _
    · simp [w,hi,Tile.q,Badge.q,deg]
  · dsimp only [b]
    rw [show w i = AddMonoidHom.id _ from ite_eq_left hi]
    rfl

end Mantle


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
