module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CouponTrial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PayMesh
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.PieceOrder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.RebasedCredit
public import OAI.NumberTheory.Langlands.Prism.StripGain

/-!
# The local trial criterion suffices for payment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open Combinatorics.Langlands

open ArithmeticIntersections Price

variable {R : Arith} [R.Coherent] {K : GField} {b : ℝ}
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {p : Z}

variable [RankCC Z] [MetricSpace Z] [BTMetric Z] [CompleteSpace Z] {o : Z}
    {X Y : R.Bundle} {w L : ℝ} {P : Profile K.G → X.Cut} {M : K.G → Score2 Y.Cut}
    {u : R.Place} {s : Arith.Specialization u} {len : R.C → ℝ}
    {I : FBand b} {k a : K.G → ℝ}
    {S : Prism (X.tensor Y).Cut o} {Q : Prism (X.tensor Y).Cut p}

open ProbabilityTheory

section

variable {i : K.G}
    (hs : IsSlots X 1 w P) (hp : s.Prismatic len) (hr : s.ReadPair len X Y)
    (hc : Y.ClearRay (M i).toScore)
    (hm : (M i).toScore.law = gaussianReal 0 1)
    (hmodel : s.PrismModel len (X.tensor Y) S)
    (hq : S.Rebases Q)
    (hz : ∀ f, S.toll p (piece X Y P I i f (M i)) = 0)

include hs hp hr hc hmodel hq hz

omit [RankCC Z] in
private lemma coupon_overlap {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g) (d) :
    Q.overlap d (piece X Y P I i f (M i)) (piece X Y P I i g (M i)) = 0 := by
  have he := (hmodel.noOverlap ..).mp (piece_noOverlap (I := I) (i := i) hs hp hr hc hf hg)
  refine le_antisymm ((hq.overlap_le
    (Prism.acute_of_bound (fun _ => (he _).le)) _).trans ?_) (Q.overlap_nonneg ..)
  rw [Prism.gain, piece_inf hs hf hg, piece_sup hs hf hg, hz,hz,hz,hz,
    add_zero, sub_zero, sub_zero, sub_zero]
  exact Prism.excess_le (fun _ => (he _).le)

include hm

private lemma gain {f g : K.G → ℝ → ℝ} {δ D ε H : ℝ}
    (hk : GraphKernel k) (hf : Eligible I w L a f) (hg : Eligible I w L a g) (hb : Bump i f g)
    (hy : s.ProperLoss len (X.tensor Y) (pieces X Y P I g M))
    (hδ : ∀ x, g i x - f i x ≤ δ) (hD : 0 ≤ D) (hH : 0 < H)
    (hv : ∀ x, payout I k f i (D*δ) x ≤ H)
    {z : Z}
    (he : gap z (Q.strip 0 H (⨆ j, pieces X Y P I f M j)) ≤ ε * (tile I / Nat.card K.G))
    (htrial : ∀ t, 0 < t → t ≤ H →
      Q.strip 0 t (piece X Y P I i (coupon (payout I k f i (D*δ)) (g i) t) (M i)) ≤ z) :
    pot k g - pot k f - D*δ^2 - ε ≤
      coin s len X Y P M (S.toll p) g I - coin s len X Y P M (S.toll p) f I := by
  let m := I.len / Nat.card K.G
  have hm0 : 0 < m := div_pos I.len_pos (Nat.cast_pos.mpr Nat.card_pos)
  let v := payout I k f i (D*δ)
  have h : Coupon v (f i) (g i) := payout_coupon hk hf hg hb _
  have bump : Bump i (pieces X Y P I f M) (pieces X Y P I g M) :=
    ⟨fun j => piece_mono hs (hb.le j), fun hj => by unfold pieces; rw [hb.eq hj]⟩
  obtain ⟨q,hq',hm',hqz⟩ := Q.strip_witness (z := z) hH.le (bump.le i)
    (Q.strip_mono 0 H (le_iSup (pieces X Y P I f M) i))
    (income := fun t => m * rise v (f i) (g i) t)
    (slope := fun t => m * share v (f i) (g i) t)
    (fun _ ht _ => by
      rw [← mul_sub,mul_left_comm _ m]
      exact mul_le_mul_of_nonneg_left (h.step ht.le) hm0.le)
    (fun t ht ht' => by
      refine ⟨_, piece_mono hs (h.le t), ?_, ?_, htrial t ht ht'⟩
      · have hw := hf.fits.single_mass i
        unfold pieces
        rw [piece_sup hs (hf.mono i) (h.mono t),
          rk_piece hs hw (hf.mono i) (fun _ => ⟨hf.nonneg _ _,hf.le _ _⟩),
          rk_piece hs hw ((hf.mono i).sup (h.mono t))
            (fun _ => ⟨le_sup_of_le_left (hf.nonneg _ _),
              sup_le (hf.le _ _) ((h.le t _).trans (hg.le _ _))⟩), hm, ← mul_sub]
        exact le_rfl
      · exact coupon_overlap hs hp hr hc hmodel hq hz (hf.mono i) (h.mono t) _)
  have hg' := hmodel.credit_bump_gap hq hy bump (by unfold pieces; rw [hz,hz]) hH hq'
  rw [← mul_sub] at hm'
  have hv' := (payout_lower hk hf hg hb hδ hD).trans (h.end_le hv)
  rw [coin, coin, ← sub_div]
  have ht : tile I / Nat.card K.G = m * I.lower := by unfold tile m; ring
  rw [le_div_iff₀ (ht.symm ▸ mul_pos hm0 I.lower_pos)]
  rw [ht] at he ⊢
  linarith only [hg',hqz,hm',he, mul_le_mul_of_nonneg_left hv' hm0.le]

end

lemma CouponTrial.pays
    {σ : u.Eval → FinPlace K} {e : u.Eval} {f : K.G → ℝ → ℝ}
    (ht : CouponTrial X Y P M Q (bandKernel (σ e)) w L I a)
    (h : LossSlots s X 1 w P σ)
    (hr : s.ReadPair e.len X Y)
    (hb : ∀ e', I.len ≤ logPrime (σ e').p)
    (hc : ∀ i, Y.ClearRay (M i).toScore)
    (hm : ∀ i, (M i).toScore.law = gaussianReal 0 1)
    (hmodel : s.PrismModel e.len (X.tensor Y) S)
    (hq : S.Rebases Q)
    (hz : ∀ (J : FBand b) i f, S.toll p (piece X Y P J i f (M i)) = 0)
    (hf : Eligible I w L a f) :
    Pays X Y P M (s.lossAt e.len) (S.toll p) I f := by
  apply pays_of_step h e hr (hmodel.credible p) hb hf (fun i => hz I i (f i))
  intro i
  obtain ⟨D,hD,hd⟩ := ht i
  refine ⟨D, ?_⟩
  intro g g' hg hg' bump δ hδ ε hε
  filter_upwards [mesh_le I, hd hg hg' bump δ hδ ε hε] with J hJ hJ'
  obtain ⟨H,hH,hv,_,he,htrial⟩ := hJ'
  exact gain h.toIsSlots (h.prism (.eval e)) hr (hc i) (hm i) hmodel hq (hz J i)
    (graph_bandKernel _) (hg.subband hJ) (hg'.subband hJ) bump
    ((hg'.subband hJ).proper h (.eval e) hr) hδ hD hH hv he htrial

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
