module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.LookProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Debt
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityDeviation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.FineLimit
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MaskRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.WatchBound
public import OAI.NumberTheory.Langlands.BaseAmbient

/-!
# Focus: penalty limit on any horizontal test cut
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory Filter
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] [A.Unit]
    (e : T.Active y) [e.Valid] (v : T.Z) {w : ℝ} (hw : 0 < w)
    [ActiveTapeAPI] [DeviationAPI] [FocusSlopeAPI] [HaveTiltTrick]

private theorem at_bound {X K} {S : Sb (e.F.bundle X).obj}
    (o : Look A e v hw S K) (full : scale v * rk K = e.R.capacity (w * scale v) S.obj)
    {p} (hp : (T.const y).mem p) :
    Tendsto
      (fun f => e.R.debt f.moment (e.sat₂ p) ((e.atlas A).label.source.cage w f S) / f.mass)
      (A.label.source.focusing w v)
      (𝓝 (scale v * (rk (p ⊔ K) - rk K))) := by
  have q : (e.atlas A).label.source.mult = 1 := A.mult
  rw [← e.rk_sat₂ ((T.const y).sup hp o.const), e.sat₂_sup hp o.const, ← e.rk_sat₂ o.const]
  exact (e.source_good A).tendsto_debt hw (e.focus_le A le_rfl) o.obs
    (by rw [e.rk_sat₂ o.const, q, one_mul]; exact full) (e.neutral_sat₂ hp)

attribute [local instance] sideFin

/-- Auxiliary to compare the observation method with the focusing statement.
The leakage penalty of a horizontal test tends, after normalization,
to its rank modulo the mask (up to center scale).
We allow tensor with a passive neutral X; for horizontal cuts of the
tape itself use unit X. -/
theorem focus_fine
    (d : e.Diagonal) [d.Good] (hd : d.Hinged v) (g : Paint T y) (X : B.R.N) :
    let S := (e.F.bundle X).dark (pigment d (fun i => hinge v (g i)))
    let K := (T.prod J).ten.cyl X (mask A hw.le g)
    let F := A.label.source.focusing w v
    F.NeBot ∧ (T.const y).mem K ∧
    rk K = max (w-cost g) 0 * (T.prod J).mass X ∧
    ∀ p, (T.const y).mem p →
      Tendsto
        (fun f => e.R.debt f.moment (e.sat₂ p) ((e.atlas A).label.source.cage w f S) / f.mass)
        F (𝓝 (scale v * (rk (p ⊔ K) - rk K))) := by
  intro S K F
  have look := looks_of A e v hw
  have k := look.mask hd g X
  have cap :
      e.R.capacity (w * scale v) S.obj =
        scale v * (max (w-cost g) 0 * (T.prod J).mass X) := by
    have hr : e.R.rk (e.F.bundle X).obj = (T.prod J).mass X := by
      rw [← Bundle.rank_eq_rk, ← WireSys.rk_top, ← e.rk_cut, e.cut_top, Sb.rk_top]
      rfl
    have c : cost (fun i => hinge v (g i)) = scale v * cost g := by
      simp [cost,mass_hinge,Finset.mul_sum]
    unfold S
    rw [Bundle.capacity_dark _ (pigment_le d _), (e.neutral_bundle X).obj.capacity,
      deg_pigment,c,hr, ← sub_eq_add_neg, mul_comm w, ← mul_sub, ← mul_assoc,
      mul_max_of_nonneg _ _ (scale_pos v).le, mul_zero]
  have rkK : rk K = max (w-cost g) 0 * (T.prod J).mass X := by
    refine le_antisymm ((mul_le_mul_iff_right₀ (scale_pos v)).mp
      ((look.bound k).trans_eq cap)) ?_
    unfold K
    rw [(T.prod _).rk_cyl]
    exact mul_le_mul_of_nonneg_right (mask_rank A hw.le g) ((T.prod J).mass_nonneg X)
  exact ⟨look.live, k.const, rkK, fun _ =>
    at_bound A e v hw k (cap.trans (congrArg _ rkK.symm)).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
