module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Amplification and aligned cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open Amp

namespace Desk.Prices

variable {D : Desk} (p : D.Prices) {w : ℝ}

lemma bot_neg (hw : 0 < w) {t : ℝ} (ht : t < 0) : p.take w t = ⊥ :=
  by_contra fun h => ht.not_ge (p.nonneg hw h)

variable [LandingAPI]

lemma pen :
    ∃ P, ∀ a : ℝ, 0 ≤ a → ∀ w s : ℝ, 0 < w →
      p.take w s ⊓ (D.H w).pkt P a ≠ ⊥ → (1 - xi) * (w - a - D.W) ≤ s := by
  have hw := D.W_ge
  obtain ⟨P,hP⟩ := LandingAPI.land D _ p.start
  refine ⟨P, fun a ha w s hw' hit =>
    descend (fun w s => 0 < w ∧ p.take w s ⊓ (D.H w).pkt P a ≠ ⊥) D.W a
      (by linarith) ?_ ?_ w s ⟨hw', hit⟩⟩
  · rintro x y ⟨hx, hy⟩
    exact p.nonneg hx (fun h => hy (by rw [h, bot_inf_eq]))
  · rintro x y hx ⟨-,hy⟩
    have hp := mul_pos eta_pos (show 0 < D.W by linarith)
    refine ⟨by linarith, hP ha hx _ hy _ (p.cut (v := -(eta * D.W))
      (by linarith) (by linarith) (by linarith) ?_
      (p.bot_neg (by linarith) (by linarith)))⟩
    unfold eta at *
    linarith

variable [AxesAPI]

lemma bound (hw : 0 < w) (t : ℝ) (ht : 0 ≤ t) :
    D.rk (p.take w t) ≤ t + (xi * w + 2 * D.W) := by
  have h := AxesAPI.law D.r hw.le
  let l := len D.B.R.G
  have top : l ((D.E w).gen) = w := h.rank
  refine rank_upper (by linarith [D.W_ge]) hw.le ((l.sb_le _).trans_eq top) ht ?_
  obtain ⟨P,hP⟩ := p.pen
  intro a ha haw ht'
  refine hP a ha w t hw (fun e => ?_)
  have j : l.sb ((D.H w).pkt P a) = a :=
    (h.packet_rank ..).trans (by rw [max_eq_left ha, min_eq_right haw])
  have E := l.modular (p.take w t) ((D.H w).pkt P a)
  rw [e, l.sb_bot, add_zero, j] at E
  exact ht'.not_ge (E ▸ (l.sb_le _).trans_eq top)

lemma common (hw : 0 < w) (hl : D.W ≤ xi * w) :
    p.take w (beta * w) ≠ ⊥ ∧
      Admissible (D.H w) D.S D.p D.R D.c (p.take w (beta * w)) ∧
      (D.E w).Rational (p.take w (beta * w)) := by
  have h := rank_lower D.W_ge hw hl (p.f w) (fun t => D.rk (p.take w t))
    (p.total hw) (p.zero hw) (p.conv hw) (p.bound hw)
  rw [show beta / 10 = 1 / 10^41 from by norm_num [beta]] at h
  have ne : p.take w (beta * w) ≠ ⊥ := by
    have p0 := lt_of_lt_of_le (by positivity) h
    intro e
    rw [e] at p0
    exact p0.ne' ((len D.B.R.G).sb_bot _)
  obtain ⟨hc,hr,-⟩ := p.cheap hw le_rfl ne
  exact ⟨ne,⟨hc,h⟩,hr⟩

omit [LandingAPI] [AxesAPI] in
lemma aligned {a b s t e u v : ℝ} (he : 1 ≤ e) (ha : e < a) (hb : e < b)
    (hu : p.take (a - e) u = ⊥) (hv : p.take (b - e) v = ⊥)
    (hle : s + t - 0.9 * e ≤ u + v) :
    D.align a b e (p.take a s) (p.take b t) := by
  have he' : s + t - (1 - 40 * eta) * e < u + v :=
    lt_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_right
      (by norm_num [eta, xi, beta]) (by linarith)) _) hle
  have h := p.cut (by linarith) ha hb he' hv
  rw [hu, Sb.bot_tensor, Mor.push_le_iff] at h
  rw [Desk.align, ← D.diag_kernel]
  exact h

include p in
lemma produce :
    ∃ n : ℕ, 1000 ≤ n ∧ ∃ C, ∀ N : ℝ, n ≤ N → D.sample n C N := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1000 (D.W / xi))
  obtain ⟨hn1, hn'⟩ := max_lt_iff.mp hn
  refine ⟨n, by exact_mod_cast hn1.le, 4 * p.C, fun N hN => ?_⟩
  have large (x : ℝ) (hx : n ≤ x) : D.W ≤ xi * x :=
    (div_le_iff₀' xi_pos).mp (hn'.le.trans hx)
  obtain ⟨m,b,h,h',hne,hb,hr⟩ := record (fun m b => p.take m b ≠ ⊥) (N := N)
    (by linarith) (fun _ _ => p.nonneg)
    (p.common (by linarith) (large _ (by linarith))).1
  have br (e) (he : 1 ≤ e) (hem : e < m) : p.take (m - e) (b - e / 3) = ⊥ :=
    not_not.mp (hr e he hem)
  have b1 := br 1 le_rfl (by linarith)
  obtain ⟨hc,r,low⟩ := p.cheap (by linarith) hb hne
  refine ⟨m, _, h, hc, r, le_trans ?_ low,
    p.aligned le_rfl (by linarith) (by linarith) b1 b1 (by linarith), ?_⟩
  · apply neg_le_neg
    refine mul_le_mul_of_nonneg_right ?_ hc.pos.le
    linarith [mul_le_mul_of_nonneg_right h' p.C_pos]
  · intro w nw wm
    have wp : 0 < w := by linarith
    obtain ⟨-,ad,rat⟩ := p.common wp (large _ nw)
    have e1 : 1 ≤ w / 1000 := by linarith
    have ew : w / 1000 < w := by linarith
    have em : w / 1000 < m := by linarith
    have bm := br _ e1 em
    have bw := p.bot_neg (sub_pos.mpr ew) (show -(w / 4000) < 0 by linarith)
    refine ⟨_, ad, rat, p.aligned e1 ew em bw bm ?_, p.aligned e1 em ew bm bw ?_⟩ <;>
      unfold beta <;> linarith only [wp]

end Desk.Prices

theorem sampleProof [PricesAPI] [LandingAPI] [AxesAPI] : SampleAPI where
  get D := (PricesAPI.get D).elim fun p => p.produce

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
