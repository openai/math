module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FarAPI
public import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Mist
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.MildOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth

/-!
# Witness ensures deposit

One good board witness, of tiny fee at every cutoff, gives the
deposit in any eligible clock. We clip this witness to obtain a
test admissible in that clock; clipping loss was already estimated
in `MildOps`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands
open Logic.Langlands.Pulse Real

variable [Scope] {M : Mission}
variable {L : ∀ [Tick], Stage M} {T P amp : ∀ [Tick], ℝ}
variable {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n]
variable {V A B : ∀ [Tick], Alphabet} {a b : ℝ}

/-- Ordinary band in the local time range. -/
structure Neighbor (T : ∀ [Tick], ℝ) (c : ∀ [Tick], Band) : Prop where
  good : Often c.Good
  width : Moderate (glim T).exp (glim c.w⁻¹)
  time : glim c.t ≼ₙ glim T
  mass : glim (log c.m) ≼ₙ glim T

/-- Witness lifted to possibly larger alphabet. -/
structure Voucher (L : ∀ [Tick], Stage M)
    (T amp : ∀ [Tick], ℝ)
    (p : ∀ [Tick], Port (V.prod (torus M.r n)) A)
    (u : ∀ [Tick], V → ℝ) (a b : ℝ)
    (q : ∀ [Tick], Port A B)
    (y : ∀ [Tick], L.F.board.Flag B) : Prop where
  power : Often (pairing y y ≤ 2*b)
  fee : ∃ ε : ∀ [Tick], ℝ, Negligible (glim T).exp (glim ε) ∧
    Often (∀ r : ℝ, 0 ≤ r → (L.F.cost .low).toll r (y.clip (-r) r) ≤ ↑ε)
  hit (c : ∀ [Tick], Band) (hc : Neighbor T c) :
    Often (3*a/4 ≤ pairing ((L.slot .low c).run q (L.veil .low c amp p u))
      ((L.atBand .low c).flag y))

variable {p : ∀ [Tick], Port (V.prod (torus M.r n)) A} {u : ∀ [Tick], V → ℝ}
variable {q : ∀ [Tick], Port A B} {y : ∀ [Tick], L.F.board.Flag B}

namespace Voucher

section
variable [Clock] (h : Voucher L T amp p u a b q y)
include h

private lemma power_dot : dot y y ≤ uf.std (2*b) := by
  rw [← ink_std]; apply ink_le; pulse [h.power]; exact id

private lemma tame : Tame y :=
  tame_dot.mpr ((limited_std _).moderate.of_le (power_nn y) h.power_dot)

private lemma free {s : ∀ [Tick], Side} {m : ∀ [Tick], ℝ} (hs : Often (s = .low))
    (hm : Moderate (glim T).exp (glim m⁻¹)) (hn : Often (0 < m))
    (hr : Moderate (glim T).exp rate) :
    Free m (L.F.cost s) (y.clip (-cap) cap) := by
  obtain ⟨ε,ne,f⟩ := h.fee
  refine ⟨_,Hazy.refl _,?_, ε * m⁻¹ * cap,ink_eq_zero.mpr ?_,?_⟩
  · unfold Fits; pulse; exact Score.inRange_clip _ (by linarith [cap_ge])
  · rw [glim_mul,glim_mul,glim_cap]
    exact (hr.trans between.moderate).of_negligible
      ((ne.mul_moderate hm).mul_moderate hr)
  · pulse [f,hs,hn] with f e pm
    have pc : 0 < cap := one_pos.trans_le cap_ge
    rw [e, show ε * m⁻¹ * cap * m / cap = ε by field_simp]
    exact f _ pc.le

private lemma hit_clip
    (w : World L P)
    (mv : Moderate base (glim (amp^2 * log (Nat.card V))))
    {c : ∀ [Tick], Band} {s : ∀ [Tick], Side} (hs : Often (s = .low))
    (hc : Neighbor T c) (bc : Bench L.toMill s c) :
    uf.std (3*a/4) ≤ dot ((L.slot s c).run q (L.veil s c amp p u))
      ((L.atBand s c).flag (y.clip (-cap) cap)) := by
  have my : Tame ((L.atBand s c).flag y) :=
    (bc.preserve w.works).tame h.tame
  have mild : Mild ((L.slot s c).run q (L.veil s c amp p u)) := by
    apply Mild.run; apply Mild.run
    apply Mild.paint _ (works_slot w.works)
    intro i
    apply mild_tag
    · pulse [w.valid] with v; exact v.climate
    · simpa only [neg_sq] using mv
  simp only [Score2.clip, Beam.flag_sup_constant, Beam.flag_inf_constant]
  refine le_trans ?_ (mild.dot_clip my wide_cap).ge
  rw [← ink_std]
  apply ink_le
  pulse [hs,h.hit c hc] with e hp
  rw [e]; exact hp

private lemma clip_dot : dot (y.clip (-cap) cap) (y.clip (-cap) cap) ≤ uf.std (2*b) := by
  refine le_trans ?_ h.power_dot
  rw [dot_self,dot_self]
  apply ink_le; pulse
  exact pow_le_pow_left₀ dist_nonneg (norm_clip_le _ (le_trans zero_le_one cap_ge)) _

private lemma score
    (w : World L P)
    (mv : Moderate base (glim (amp^2 * log (Nat.card V))))
    (ha : 0 < a)
    {c : ∀ [Tick], Band} {s : ∀ [Tick], Side} (hs : Often (s = .low))
    (hc : Neighbor T c) (bc : Bench L.toMill s c)
    {x : ∀ [Tick], (L.slot s c).Flag A}
    (d : Infinitesimal (glim (dist x (L.veil s c amp p u)))) :
    uf.std (a/2) ≤ dot ((L.slot s c).run q x)
      ((L.atBand s c).flag (y.clip (-cap) cap)) := by
  have ly := (limited_std _).of_le (power_nn _) h.clip_dot
  apply le_of_lt
  apply mist_lt
  have ie : Infinitesimal (gap ((L.slot s c).run q x)
      ((L.slot s c).run q (L.veil s c amp p u))) := by
    rw [gap_run]; exact (infinitesimal_ink _).mpr d
  rw [mist_dot ie]
  · refine lt_of_lt_of_le ?_ (mist_mono (h.hit_clip w mv hs hc bc))
    rw [mist_std,mist_std]
    pulse; linarith
  · rw [(bc.preserve w.works).self]; exact ly

end

theorem deposit (h : Voucher L T amp p u a b q y)
    (w : World L P) (ht : Huge (glim T))
    (lv : Limited (glim (amp^2 * log (Nat.card V))))
    (ha : 0 < a) (hb : 0 < b) : Deposit L T amp p u a b := by
  intro _ hr r z g hz hs m t d
  have neighbor (i : ∀ [Tick], r.row) : Neighbor T (r.band i) := by
    have e := g.bench i
    refine ⟨e.good,hr.trans e.width,t i,?_⟩
    have : glim (log (r.band i).m) = glim (log r.m) := by
      pulse [g.good] with k; rw [k.mass]
    rw [this]; exact m
  have pm : 0 < glim r.m := by
    obtain ⟨i,_⟩ := often_max (fun _ : r.row => 0)
    pulse [g.good,(g.bench i).good] with k ki
    exact k.mass i ▸ ki.mp
  have mn : Often (0 < r.mass) := by
    pulse [pm] with p; exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) p
  have mm : Moderate (glim T).exp (glim r.mass⁻¹) := by
    refine (moderate_inv_of_log ht pm m).of_abs_le ?_
    pulse [pm,mn] with p n
    rw [abs_of_pos (inv_pos.mpr n),abs_of_pos (inv_pos.mpr p)]
    exact inv_anti₀ p
      (le_mul_of_one_le_left p.le (Nat.one_le_cast.mpr Fintype.card_pos))
  have ty := h.tame.clip wide_cap.pos.le
  have j : uf.std (a/2) ≤ dot (L.F.board.run q z) (y.clip (-cap) cap) := by
    refine le_trans ?_ (hz.test _ _ ty (h.free hs mm mn hr))
    unfold Recipe.board
    exact le_ink_avg fun i => h.score w lv.moderate ha hs (neighbor _) (g.bench _) (d i)
  have cs := dot_cauchy (hz.tame.run q) ty
  rw [dot_run] at cs
  have j₂ : uf.std (a/2) ^ 2 ≤ dot z z * uf.std (2*b) :=
    (pow_le_pow_left₀ (by pulse; positivity) j _).trans
      (cs.trans (mul_le_mul_of_nonneg_left h.clip_dot (power_nn _)))
  refine le_of_mul_le_mul_right ?_ (show 0 < uf.std (2*b) by pulse; positivity)
  refine le_trans ?_ j₂
  apply le_of_eq
  pulse; field_simp; ring

end Voucher
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
