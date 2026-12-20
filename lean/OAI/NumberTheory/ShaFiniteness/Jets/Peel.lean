module
public import OAI.NumberTheory.ShaFiniteness.Jets.Cauchy

/-!
## Estimating a simple pole from the opposite principal part

An elementary residue-type estimate. Suppose a function has only two poles,
one simple, and we know a local representative of the principal part at the
other. Peel off high order poles by explicitly bounded functions; for the final
two simple poles, symmetry identifies the principal coefficients up to sign.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.FF

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Divisor Filter

variable {E : Geo} {w : World} {P : Pt} {f g : FF E}

lemma Fits.single {D : Divisor} (h : f.Fits D) (hd : degree D = 1) :
    f.Fits (D - atom (abelSum D)) := by
  rcases eq_or_ne f 0 with rfl|hne
  · exact fits_zero _
  obtain ⟨d,hf⟩ := exists_div hne
  have h0 : 0 ≤ d+D := neg_le_iff_add_nonneg.mp (hf.fits_iff.mp h)
  have hd' : degree (d+D) = 1 := by simp [hf.deg,hd]
  obtain ⟨Q,hQ⟩ := has_pos h0 (by intro e; simp [e] at hd')
  have e := eq_of_degree (atom_le h0 hQ) (by simp [hd'])
  have ha : Q = abelSum D := by simpa [hf.abel] using congrArg abelSum e
  rw [← ha, e, hf.fits_iff, neg_sub, add_sub_cancel_right]

lemma symmetry (h : f.Fits (atom 0 + atom P)) : reflect (shift P f) = f := by
  apply ext
  have avoid (R : Pt) : ∀ᶠ Q in cofinite, Q ≠ R := le_cofinite_iff_eventually_ne.mp le_rfl _
  filter_upwards [avoid 0, avoid P] with Q hQ hQ'
  rw [eval_reflect, eval_shift, add_comm, ← sub_eq_add_neg]
  rcases eq_or_ne (P-Q) Q with e|e
  · rw [e]
  have hc : (constant (E := E) (f.eval Q)).Fits (atom 0 + atom P) :=
    fun R => (reg_constant ..).mono (neg_nonpos.mpr
      (add_nonneg (atom_nonneg 0 R) (atom_nonneg P R)))
  have hreg : f.Reg Q := h.reg (by simp [hQ,hQ'])
  have hs := (fits_sub_atom.mpr ⟨h.sub hc,
    by simpa [hQ,hQ'] using hreg.peel⟩ :
    (f - constant (f.eval Q)).Fits (atom 0 + atom P - atom Q)).single (by simp)
  have ne := sub_ne_zero.mpr hQ'.symm
  have ne' : P-Q ≠ P := by simpa using hQ
  have hv : (f - constant (f.eval Q)).Van (P-Q) 1 := by
    simpa [e,ne,ne'] using hs (P-Q)
  simpa [eval_sub (show f.Reg (P-Q) from h.reg (by simp [ne,ne']))
    (reg_constant ..), sub_eq_zero] using hv.eval_eq

def coeff (f : FF E) (P) := (f * param E P).eval P

lemma coeff_opposite (h : f.Fits (atom 0 + atom P)) : coeff f P = -coeff f 0 := by
  have : reflect (shift P (f * param E P)) = -(f * param E 0) := by
    simp [symmetry h]
  simpa only [coeff, eval_reflect, eval_shift, eval_neg, neg_zero, zero_add] using congrArg (fun g : FF E => g.eval 0) this

lemma coeff_eq (hf : f.Van P (-1)) (h : (g - f).Reg P) :
    coeff g P = coeff f P := by
  have hv := h.mul_right (jump_param E P).van
  unfold coeff
  rw [← sub_add_cancel g f, add_mul, eval_add (hv.reg (by decide))
    (show (f * param E P).Reg P from hf.mul (jump_param E P).van), hv.eval_eq, zero_add]

lemma pole_large (hn : P ≠ 0) (hp : E.rho w P * E.slack w ^ 32 < 1) (n) :
    1 ≤ w.v ((pole E n).eval P) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pole]
  | one =>
    rw [pole, eval_inv, map_inv₀]
    mist only [hp, hn, (u_local hp).2]
  | more n h _ =>
    have hj : (pole E n).Jump P 0 := by
      rw [jump_zero_iff, ← w.v.pos_iff]; exact one_pos.trans_le h
    rw [pole, eval_mul (reg_x hn) hj.reg, map_mul]
    mist only [hp, x_lower hn hp, h]

variable {D : Disk E w}

lemma peel_ratio (h : D.Tiny) (h0 : D.center = 0) (n) :
    ∃ k, D.Holds k (E.slack w ^ 27) ∧ k * pole E n = u E * pole E (n+1) := by
  rcases pole_ratio E n with e|e
  · refine ⟨1, ⟨fun _ => reg_one _, fun _ => by rw [eval_one]; mist only⟩, ?_⟩
    rw [e, ← mul_assoc, mul_inv_cancel₀ (jump_u E).ne]
  refine ⟨x E * u E ^ 2, ?_, by rw [e]; ring⟩
  have ht (P) (hp : P ∈ D) : E.rho w P * E.slack w ^ 32 < 1 := by
    simpa [h0] using h.lt hp
  apply D.holds_of_shell
  · intro P hp
    rcases eq_or_ne P 0 with rfl|hne
    · exact ((jump_x E).mul ((jump_u E).pow 2)).van
    · exact (reg_x hne).times ((u_local (ht P hp)).1.power 2)
  filter_upwards [D.near, D.avoid 0] with P hp hne
  obtain ⟨hu,hu',_⟩ := u_local (ht P hp)
  rw [eval_mul (reg_x hne) (hu.power 2), eval_pow]
  mist only [hu', x_upper E w P]

lemma peel (h : D.Tiny) (h0 : D.center = 0) (hne : P ≠ 0) {B : ℝ} {j : ℕ}
    (hj : 0 < j) (hp : f.Van P (-1))
    (hf : ∀ Q, Q ≠ 0 → Q ≠ P → f.Reg Q)
    (hg : D.Holds g B) (hfg : (f - g * pole E j).Reg 0) :
    w.v (coeff f P) ≤ B * (E.slack w ^ 40 / D.r) ^ j := by
  have hz : (0 : Pt) ∈ D := h0 ▸ D.mem
  induction j, hj using Nat.le_induction generalizing f g B with
  | base =>
    have hv : (g * pole E 1).Van 0 (-1) :=
      (hg.reg hz).mul_right (jump_pole E 1).van
    have hv' : f.Van 0 (-1) := by simpa using (hfg.mono (show (-1:ℤ) ≤ 0 by decide)).add hv
    have hs : f.Fits (atom 0 + atom P) := by
      intro Q
      rcases eq_or_ne Q 0 with rfl|hq
      · simpa [hne.symm] using hv'
      rcases eq_or_ne Q P with rfl|hq'
      · simpa [hq] using hp
      · simpa [hq, hq'] using hf Q hq hq'
    rw [coeff_opposite hs, coeff_eq hv hfg, coeff, param_zero, pole,
      inv_mul_cancel_right₀ (jump_u E).ne, pow_one]
    mist only [D.pos, D.le_one, hg.le hz]
  | succ j hj ih =>
    obtain ⟨k,hk,he⟩ := peel_ratio h h0 j
    let L := Chart.std E 0
    have hl : D.Price L (E.slack w ^ 13 / D.r) := by
      have := h.price
      rw [h0] at this
      exact this
    have hg' := (hl.tail hg).mul hk
    let a := constant (g.eval 0) * pole E (j+1)
    have ha Q (hq : Q ≠ 0) : a.Reg Q :=
      (reg_constant ..).times (reg_pole E (by omega) hq)
    have hfg' : (f-a - L.tail g * k * pole E j).Reg 0 := by
      have e : L.tail g * u E = g - constant (g.eval 0) := by
        simpa [L] using L.tail_eq g
      rw [mul_assoc, he, ← mul_assoc, e, sub_mul]
      change (f-a-(g * pole E (j+1)-a)).Reg 0
      simpa
    have hp' := hp.sub ((ha P hne).mono (by decide))
    rw [coeff_eq hp' (by simpa using ha P hne), pow_succ', ← mul_assoc]
    have := ih hp' (fun Q hq hq' => (hf Q hq hq').sub (ha Q hq)) hg' hfg'
    rwa [show B * (E.slack w ^ 13 / D.r) * E.slack w ^ 27 =
      B * (E.slack w ^ 40 / D.r) by ring] at this

end OAI.NumberTheory.ShaFiniteness.Jets.FF
