module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Offer
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Law.Draw

/-! # Endpoint and centered interpolation under stress -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Duty

variable {S A Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]
  {D : Duty S A Λ} {f g : S → ℝ} {c : A}

variable {a cap j t w T : ℝ} {U : Set S} {b : ℝ} {X : Λ}

section
variable (D f g c a cap j t w T X)

/-- Stress test at t on a finite-T denominator clip. -/
structure Stress : Prop where
  law : D.Law
  root : Flat f
  opp : Flat g
  ja : j ∈ Icc 0 a
  short : 0 < t
  deep : max t cap < T
  room : w + cap ≤ (a-j)*T
  left : X ≤ D.pay f
  shifted : X ≤ shift
    (D.step (fun _ => 0) c a T ⊔ shift (D.pay g ⊔ D.pay f) (-w)) (w-j*t)
end

private lemma chord_const {q : ℝ → Λ} (ch : Chord q) (b : ℝ) :
    Chord (fun s ↦ shift (q s) b) := by
  intro s t z hs ht hz x r v h k
  rw [shift_shift] at h k ⊢
  convert ch hs ht hz h k using 2
  ring

private lemma chord_line {q : ℝ → Λ} (ch : Chord q) (j b : ℝ) :
    Chord (fun s ↦ shift (q s) (-(b+j*s))) := by
  convert chord_const (ch.tilt (-j)) (-b) using 1
  funext s
  rw [shift_shift]
  congr 1
  ring

private lemma grant (law : D.Law) (hf : Flat f) {v : ℝ}
    (hf' : ∀ x ∈ U ∩ D.fits c t, b + v ≤ f x) :
    ∀ᶠ F in atBot, shift (D.pay f) v ≤ shift (D.box (fun _ => 0) U F c t) (-b) := by
  obtain ⟨C,hC⟩ := hf
  filter_upwards [eventually_le_atBot (-C-b-v)] with F hF
  rw [shift_le_iff, shift_shift, ← neg_add, box, base, ← law.add (flat_zone (.const _) ..)]
  apply law.anti ((flat_zone (.const _) ..).add (.const _)) ⟨_,hC⟩
  intro x
  beta_reduce
  unfold zone
  split
  · rw [zero_add]
    exact hf' x (by assumption)
  · linarith [(abs_le.mp (hC x)).1]

private lemma boxes_comparable (law : D.Law)
    (U : Set S) (c : A) (F s t u v : ℝ) :
    ∃ C, shift (D.box (fun _ => 0) U F c s) u ≤
      shift (shift (D.box (fun _ => 0) U F c t) v) C := by
  obtain ⟨z,hz⟩ : ∃ z, D.box (fun _ => 0) U F c s ≤
      shift (D.box (fun _ => 0) U F c t) z :=
    law.comparable (flat_zone (.const _) ..) (flat_zone (.const _) ..)
  use z+u-v
  rw [shift_shift, shift_le_iff, shift_shift, show v+(z+u-v)+ -u = z by ring]
  exact hz

variable (h : Stress D f g c a cap j t w T X)
include h

lemma Stress.endpoint (stamp : EndOffer D f g c a cap U b) :
    ∀ᶠ F in atBot, X ≤ shift (D.box (fun _ => 0) U F c t) (-(b+j*t)) := by
  obtain ⟨cap',root,chord,duration⟩ := stamp
  obtain ⟨d,⟨td,dd⟩,high⟩ := duration t h.short
  have dT := dd.trans_lt h.deep
  have jt := mul_nonneg h.ja.1 h.short.le
  let Z (F s : ℝ) := shift (D.box (fun _ => 0) U F c s) (-(b+j*s))
  have start : ∀ᶠ F in atBot, D.pay f ≤ Z F 0 := by
    rw [← shift_zero (D.pay f)]
    exact grant h.law h.root (fun x hx ↦ by simpa using root x hx.1)
  have now : ∀ᶠ F in atBot, shift (D.pay f) (-(j*t)) ≤ Z F t :=
    grant h.law h.root (fun x hx ↦ by simpa using root x hx.1)
  have coupon : ∀ᶠ F in atBot, shift (D.pay g) (-(j*t)) ≤ Z F d := by
    apply grant h.law h.opp
    intro x hx
    linarith [high x hx, mul_le_mul_of_nonneg_right h.ja.2 (sub_nonneg.mpr td)]
  have far : ∀ᶠ F in atBot, shift (D.step (fun _ => 0) c a T) (w-j*t) ≤ Z F T := by
    apply grant h.law (D.flat_charge (.const _) ..)
    intro x hx
    rw [charge, ite_eq_left hx.2]
    linarith [h.room]

  filter_upwards [start, now, coupon, far, chord] with F z p m k q
  have high : X ≤ Z F d ⊔ Z F T ⊔ shift (D.pay f) (-(j*t)) := by
    refine h.shifted.trans ?_
    rw [shift_sup, shift_shift, shift_sup, show -w + (w-j*t) = -(j*t) by ring,
      ← sup_assoc, sup_comm (Z F d)]
    exact sup_le_sup (sup_le_sup k m) le_rfl
  refine (le_inf h.left high).trans ?_
  rw [← inf_sup_assoc_of_le _ (shift_le _ (neg_nonpos.mpr jt))]
  refine sup_le ((inf_le_inf z le_rfl).trans ?_) p
  have ch : Chord (Z F) := chord_line q j b
  exact ch.two_depth (fun _ _ _ _ ↦ boxes_comparable h.law ..) h.short.le td dT

lemma Stress.center (m : Medal D f g c a cap U b) :
    ∀ᶠ F in atBot, X ≤ shift (D.box (fun _ => 0) U F c t) (-(b+j*t)) := by
  rcases m with e | ⟨W,y,H,u,l,hy,rfl,rfl,m0,mH,ch⟩
  · exact h.endpoint e
  filter_upwards [h.endpoint m0, h.endpoint mH, ch t h.short] with F z k q
  rw [show u*y+l+j*t = l+j*t+u*y by ring]
  refine le_trans (le_inf ?_ ?_) ((chord_line q u (l+j*t)).inf hy.1 hy.2)
  · simpa using z
  · rw [show l+j*t+u*H = u*H+l+j*t by ring]
    exact k

lemma Stress.pay_approx (offers : Offers D f g c a cap) {ε : ℝ} (he : 0 < ε) :
    X ≤ shift (D.step f c j t) ε := by
  obtain ⟨J,m,cov⟩ := offers ε he
  obtain ⟨F,high⟩ : ∃ F, ∀ z ∈ J,
      X ≤ shift (D.box (fun _ => 0) z.1 F c t) (-(z.2+j*t)) :=
    Eventually.exists (f := atBot) (J.eventually_all.mpr fun z hz => h.center (m z hz))
  rw [step, ← neg_neg ε, ← h.law.add (D.flat_charge h.root ..)]
  refine h.law.glue J (fun z x ↦
    zone (fun _ => 0) F (z.1 ∩ D.fits c t) x + (z.2+j*t))
    h.root (fun _ _ => (flat_zone (.const _) ..).add (.const _))
    ((D.flat_charge h.root ..).add (.const _)) h.left ?_ ?_
  · intro z hz
    rw [h.law.add (flat_zone (.const _) ..)]
    exact high z hz

  · intro x
    rw [charge]
    split
    · next hx =>
      obtain ⟨z,hz,p,r⟩ := cov x
      exact Or.inr ⟨z,hz,by rw [zone, ite_eq_left ⟨p,hx⟩]; linarith⟩
    · exact Or.inl (by linarith)

lemma Stress.pays (offers : Offers D f g c a cap) : X ≤ D.step f c j t := by
  have cts : IsClosed {r | X ≤ shift (D.step f c j t) r} := by
    simpa only [gap_eq_zero] using isClosed_eq (continuous_gap_shift X (D.step f c j t))
      (continuous_const (y := (0:ℝ)))
  rw [← shift_zero (D.step f c j t)]
  exact cts.closure_subset (closure_mono
    (show Ioi 0 ⊆ {r | X ≤ shift (D.step f c j t) r} from fun _ hr => h.pay_approx offers hr)
    (show 0 ∈ closure (Ioi (0:ℝ)) by simp))

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
