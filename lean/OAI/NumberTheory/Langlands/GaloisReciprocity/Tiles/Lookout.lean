module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Voucher
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mist
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Gauge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlatFee
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# High lookout

Obtain a voucher from a distant high frame and tests at low slots.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse Real

variable [Scope] [Clock] {M : Mission}
variable {L : ∀ [Tick], Stage M}
variable {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n]
variable {V A B : ∀ [Tick], Alphabet}
variable {D : ∀ [Tick], Drum B}
variable {J : Type} [Fintype J] [Nonempty J]

/-- Lookout data: a high frame with low-slot probes.
The positive probe reading `x` has the answer pairing supplied by
high-to-low pressure. Once cooled down, it's close to
the literal column hiding. -/
structure Lookout
    (T amp : ∀ [Tick], ℝ)
    (p : ∀ [Tick], Port (V.prod (torus M.r n)) A)
    (u : ∀ [Tick], V → ℝ) (a b : ℝ)
    (q : ∀ [Tick], Port A B)
    (S : ∀ [Tick], Reel L.toMill D .high J)
    (ε : HR) : Prop where
  drum : Drum.Good D
  budget : mist (ink D.l) ≤ uf.std b
  framed : Reel.Framed L.C S ε
  err : Infinitesimal ε
  tall : Moderate fuel (glim T).exp
  thin : Negligible fuel (glim (S.recipe L.C).crest)
  watch (c : ∀ [Tick], Band) (hc : Neighbor T c) :
    Bench L.toMill .low c ∧
    ∃ x : ∀ [Tick], (L.slot .low c).Flag B, Tame x ∧
      mist (ink D.f - ink D.l) ≤ mist (dot ((L.atBand .low c).flag S.z) x) ∧
      let cold : ∀ [Tick], (L.slot .low c).Flag B := (L.slot .low c).play (D.cold L.C)
      uf.std a ≤ mist (dot cold (x+cold)) ∧
      Infinitesimal (gap (x+cold) ((L.slot .low c).run q (L.veil .low c amp p u)))

variable {T P amp : ∀ [Tick], ℝ} {p : ∀ [Tick], Port (V.prod (torus M.r n)) A}
variable {u : ∀ [Tick], V → ℝ} {q : ∀ [Tick], Port A B}
variable {a b : ℝ} {S : ∀ [Tick], Reel L.toMill D .high J} {ε : HR}

namespace Lookout
variable (h : Lookout T amp p u a b q S ε)
include h

private lemma small_fee (hw : Often L.toMill.Works) :
    ∃ t : ∀ [Tick], ℝ, Negligible (glim T).exp (glim t) ∧
      Often (∀ r : ℝ, 0 ≤ r →
        (L.F.cost .low).toll r ((S.center L.C).clip (-r) r) ≤ ↑t) := by
  obtain ⟨k,m,e⟩ := h.framed.steam.cross
  refine ⟨k * (S.recipe L.C).crest,h.tall.of_negligible ?_,?_⟩
  · rw [glim_mul]; exact m.mul_negligible h.thin
  pulse [e,hw] with e w
  intro r _
  have tot := w.sound.cost_total .low
  rw [Fee.toll,tot,mul_zero,EReal.coe_zero,add_zero]
  refine (neutral_fee_clip tot _ _ _).trans ?_
  rw [Reel.center,Drum.center,← Screen.play_scale]
  exact (neutral_fee_play tot _ _).trans e

variable [FrameAPI]
variable (w : World L P)
include w

omit [FrameAPI] in
private lemma gauge : Gauge D L.C :=
  ⟨h.drum,by pulse [w.valid] with v; exact v.climate⟩

private lemma profile :
    ProfileBound D L.C 1 S.z (12 * (Nat.card J : HR)^2 * ε) :=
  FrameAPI.frame h.drum w.works (h.gauge w).climate _ _
    h.framed.ready h.framed.steam h.framed.cal

private lemma power : mist (dot (S.center L.C) (S.center L.C)) ≤ uf.std b := by
  have d := (h.profile w).defect
  have e : mist (12 * (Nat.card J : HR)^2 * ε) = 0 :=
    mist_zero.mpr (((limited_ofNat _).mul ((limited_natCast _).pow _)).mul_infinitesimal h.err)
  rw [dot_self]
  refine le_trans (mist_mono (le_trans ?_ d)) ?_
  · exact le_add_of_nonneg_right (div_nonneg (gap2_nonneg ..) (by norm_num))
  · rw [map_add,e,add_zero]; exact h.budget

private lemma seen (c : ∀ [Tick], Band) (hc : Neighbor T c) :
    uf.std a ≤ mist (dot ((L.slot .low c).run q (L.veil .low c amp p u))
      ((L.atBand .low c).flag (S.center L.C))) := by
  obtain ⟨bench,x,tx,hzx,cp,d⟩ := h.watch c hc
  let cold : ∀ [Tick], (L.slot .low c).Flag B := (L.slot .low c).play (D.cold L.C)
  let z : ∀ [Tick], (L.slot .low c).Flag B := (L.atBand .low c).flag S.z
  have rank := bench.rank w.works
  have pv := bench.preserve (A := B) w.works
  rw [← mist_dot d]
  swap
  · rw [pv.self,← limited_mist]
    exact (limited_std _).of_le (UFrame.trim_nonneg (power_nn _)) (h.power w)
  have g := h.gauge w
  have i := g.profile (works_rank w.works) (h.profile w)
  have ec : Hazy ((L.atBand .low c).flag (S.center L.C)) (z + cold) := by
    unfold Reel.center
    refine (i.preserve_center g.opp rank pv _).trans (hazy_of_eq ?_)
    pulse; simp [Drum.center,copies,z,cold]
    congr 1; exact Score2.toScore_injective (Score.scale_one _)
  have zz : 0 ≤ mist (dot (x+cold) z) := by
    refine le_trans ?_ (mist_mono (dot_super x cold z))
    have k : dot z cold = -(ink D.f - ink D.l) := by
      simpa using (i.preserve g.opp rank pv).cold
    rw [map_add,dot_comm x z,dot_comm cold z,k,map_neg]
    rw [← sub_eq_add_neg,sub_nonneg]; exact hzx
  have tc : Tame cold := g.opp.two.play rank
  rw [dot_comm,ec.gsubst_dot (tx.plus tc)]
  refine cp.trans (le_trans ?_ (mist_mono (dot_super ..)))
  rw [map_add,dot_comm z]; exact le_add_of_nonneg_left zz

theorem voucher (ha : 0 < a) (hb : 0 < b) :
    Voucher L T amp p u a b q (S.center L.C) where
  power := by
    have : glim (pairing (S.center L.C) (S.center L.C)) < uf.std (2*b) := by
      apply mist_lt
      rw [← mist_ink,mist_std]
      exact (h.power w).trans_lt (by pulse; linarith)
    pulse [this] with d; exact d.le
  fee := h.small_fee w.works
  hit c hc := by
    have : uf.std (3*a/4) < glim (pairing ((L.slot .low c).run q (L.veil .low c amp p u))
        ((L.atBand .low c).flag (S.center L.C))) := by
      apply mist_lt
      rw [← mist_ink,mist_std]
      exact lt_of_lt_of_le (by pulse; linarith) (h.seen w c hc)
    pulse [this] with d; exact d.le

end Lookout
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
