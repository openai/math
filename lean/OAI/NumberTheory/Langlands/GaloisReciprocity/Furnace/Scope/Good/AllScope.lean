module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Scope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Positive
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.PairD1
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.SignSupport
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.SignProof

/-!
# Two general principles on good scopes
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open _root_.MeasureTheory Set

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A B : Alphabet} {P : F.Plan A} {δ : ℝ}


variable {U W : Screen S} {κ : Type} [Fintype κ]

namespace Scope.Good

open MeasureTheory.Langlands

variable {D : Scope κ P W} (g : D.Good δ) (σ : Sampler P δ)

include g in
theorem mean_err (Z : W.Flag B) (hz : Z.InRange 0 1) : |D.mean Z - Z.mean| ≤ δ^4 := by
  have m : AddsTo unitVol (fun t => D.right (Z.ge t)) (D.mean Z) := by
    unfold Scope.right Scope.mean FinLaw.expect Packet.right Packet.mean
    apply AddsTo.finsetSum
    intro i _
    apply AddsTo.finsetSum
    intro a _
    apply AddsTo.const_mul
    apply AddsTo.finsetSum
    intro j _
    apply AddsTo.const_mul
    simp_rw [← Beam.ge_flag]
    exact adds_rank (Beam.flag_inRange _ hz)
  exact (m.sub (adds_rank hz)).abs_le (adds_const _) (fun t => g.right_err _)

include g in
theorem likely {Y : σ.Sample → W.Flag A} {fee : Fee W} {v : ℝ}
    (e : Experiment σ.p δ (D.meter σ) Y fee v)
    (hy : ∀ w, (Y w).mean = leftMass σ w) :
    Likely σ.p δ fun w => Plan.Support δ P.M (2*P.M/v) fee D.obj (sign P.M (Y w)) :=
  e.likely signing σ.valid.radius (g.fair σ e.rank (fun _ => g.mean_err _) Y hy)

private theorem diff (x : U.Cut A) (Y Z : U.Flag A) {r : ℝ} (h : Y.d1 Z ≤ r) :
    (Score2.ind x).pair Y - (Score2.ind x).pair Z ≤ U.rank * r := by
  rcases U.rank_spec with e|e
  · rw [U.trivial_flag Y e, U.trivial_flag Z e, e, zero_mul, sub_self]
  · rw [Score.pair_comm, Score.pair_comm _ Z.toScore, e, one_mul]
    refine (le_abs_self _).trans (le_trans ?_ h)
    have b := Score.abs_pair_sub_le_d1 Y.l2.l1 Z.l2.l1 zero_le_one
      ((Score.inRange_ind x).mono (by norm_num) le_rfl)
    rwa [one_mul] at b

include g in
theorem lip (Y Z : W.Flag A) (i : P.ι) (a : σ.Ω i)
    (h : ∀ j, let b := ((D.T i a.1).e j).right
      (b.flag Y).d1 (b.flag Z) ≤ 2 * fraction P i) :
    (D.meter σ).tick (.refl A) Y i a - (D.meter σ).tick (.refl A) Z i a ≤
      4 * fraction P i ^ 2 :=
  (g.small i a.1).lip (pow_le_one₀ σ.valid.pos.le σ.valid.lt.le) (σ.lot.nonneg i)
    _ _ _ _ (fun j => diff _ _ _ (h j))

end Scope.Good
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
