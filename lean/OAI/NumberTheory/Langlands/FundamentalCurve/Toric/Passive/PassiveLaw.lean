module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.PassiveBr
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice

/-!
# Padding preserves axis laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open scoped Ac

namespace Passive

open CategoryTheory.Langlands

private lemma extends_fill {L M : Type*} [SemilatticeSup L] [BoundedOrder L]
    [SemilatticeSup M] [BoundedOrder M] (f : L → M) (hb : f ⊥ = ⊥) (ht : f ⊤ = ⊤)
    (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) {ι} [Fintype ι] {x : ι → L}
    (h : Finset.univ.sup x = ⊤) : Finset.univ.sup (fun i => f (x i)) = ⊤ := by
  classical
  rw [← ht, ← h]
  clear h
  induction Finset.univ (α := ι) using Finset.induction_on <;> simp_all

section
variable {R : Arith} (P : R.Bundle) (hp : P.Neutral) (hr : P.rank = 1)
include hp hr

lemma d_pad {A : R.Bundle} {x : A.Cut} (h : A.Rational x) :
    (P.tensor A).d (.tensor ⊤ x) = A.d x := by
  rw [Bundle.d_tensor P.rational_top h, P.d_top, hp.deg, rank_fst, hr]
  simp

theorem law [NeutralTensor R] {w : ℝ} {H : HB R w} (L : H.Law) :
    (H.pad P).Law where
  neutral := hp.tensor L.neutral
  rank := (show _ = P.rank * H.E.rank from R.rank_tensor ..).trans (by rw [hr, L.rank, one_mul])
  mono x _ _ h := Sb.tensor_mono le_rfl (L.mono x h)
  packet_rank x t := (rank_pad P _ hr).trans (L.packet_rank x t)
  rational x t := P.rational_top.tensor (L.rational x t)
  fill x t h₁ h₂ h₃ :=
    extends_fill ((⊤ : P.Cut).tensor) (Sb.tensor_bot ..) (Sb.top_tensor_top ..)
      (Sb.tensor_sup _) (L.fill x t h₁ h₂ h₃)
  height x t ht := by
    dsimp [HB.pad]
    rw [d_pad P hp hr (L.rational x t)]
    exact L.height x t ht
  integral_head t := P.integral_aid.tensor (L.integral_head t)
  idempotent t := by
    dsimp [HB.pad]
    rw [← tMap_seq, Mor.aid_seq, L.idempotent]
  range t := by
    dsimp [HB.pad]
    rw [Mor.range_tensor, L.range, Mor.range_aid]
  ker t := by
    dsimp [HB.pad]
    rw [← L.ker, Sb.top_tensor]
    exact ((tLeft_exact P.gen).sub_ker _).symm
  integral_rot ζ := P.integral_aid.tensor (L.integral_rot ζ)
  rot_one := by
    dsimp [HB.pad]
    rw [L.rot_one, tMap_aid]
    rfl
  rot_mul ζ η := by
    dsimp [HB.pad]
    rw [L.rot_mul, ← tMap_seq, Mor.aid_seq]
  rot_pkt ζ x t := by
    dsimp [HB.pad]
    rw [Sb.push_tensor, Mor.aid_push, L.rot_pkt]

end

theorem local_law {B : Base} [∀ v : B.R.Place, v.canSpec.Good]
    (P : B.R.Bundle) {w : ℝ} {H : HB B.R w} (L : HB.Local B H) :
    HB.Local B (H.pad P) where
  fill {F} v a b _ _ x t h₁ h₂ h₃ h₄ := by
    simp only [HB.pad, Specialization.sp_rgt]
    let p := B.place F v.toPlace
    exact extends_fill (p.rgt a b P H.E) (p.rgt_bot ..) (p.rgt_top ..)
      (p.rgt_sup a b P H.E) (L.fill v a b x t h₁ h₂ h₃ h₄)
  contact v _ _ _ _ _ _ hx hy hz hle hz' h := by
    simp only [HB.pad, Specialization.sp_rgt]
    exact Place.rgt_mono _ _ _ P H.E (L.contact v hx hy hz hle hz' h)

end Passive
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
