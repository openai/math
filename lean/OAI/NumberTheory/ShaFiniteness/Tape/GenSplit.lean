module

public import OAI.NumberTheory.ShaFiniteness.Tape.Module
public import OAI.NumberTheory.ShaFiniteness.Op.Radix

/-!
# Generation and radix splitting

Single-cut case. We only need binary radix (scalar) decompositions; an induction
gives a grid for the two-prime version.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Square
open Stage.Obj

variable {D : Script} (S : Square D) {s w d e : ℝ}

/-- Abstract two-piece decomposition. -/
private theorem gen_pair (T) {p q : D.R}
    (hp : p.Good D.n) (hq : q.Good D.n) (sp : p.Scalar) (sq : q.Scalar)
    (wp : (s+d) + p.cost D.n ≤ w) (wq : (s+e) + q.cost D.n ≤ w)
    (hl : w ≤ s + d + e)
    (h : ∀ f : D.R, f.Good D.n → f.cost D.n ≤ d+e →
      ∃ g r : D.R, f = p*g + q*r ∧ g.Good D.n ∧ r.Good D.n ∧
        g.cost D.n ≤ d ∧ r.cost D.n ≤ e ∧ g.Like f ∧ r.Like f) :
    S.gen T s w =
      (S.send p (s+d) w).map (S.gen T s (s+d)) ⊔ (S.send q (s+e) w).map (S.gen T s (s+e)) := by
  refine le_antisymm ((S.gen_le_iff ..).mpr ?_)
    (sup_le (S.module_gen T s hp sp wp) (S.module_gen T s hq sq wq))
  intro f hf sc hw
  obtain ⟨g,r,hf',hg,hr,wg,wr,lg,lr⟩ := h f hf (by linarith)
  have sg := add_le_add_right wg s
  have sr := add_le_add_right wr s
  rw [hf', S.send_add (hp.mul hg) (hq.mul hr) (D.wc_mul hp hg wp sg) (D.wc_mul hq hr wq sr),
    S.send_mul hp hg wp sg,S.send_mul hq hr wq sr]
  apply Hom.add_map_le
  · rw [Hom.comp_map]
    exact le_sup_of_le_left (Hom.map_mono _ (S.map_le_gen T hg (lg.scalar sc) sg))
  · rw [Hom.comp_map]
    exact le_sup_of_le_right (Hom.map_mono _ (S.map_le_gen T hr (lr.scalar sc) sr))

theorem gen_radix (T q) (hd : 0 ≤ d) (he : 0 ≤ e) (hw : w = s+d+e) :
    S.gen T s w =
      (S.send 1 (s+d) w).map (S.gen T s (s+d)) ⊔
      (S.send (D.pow q d) (s+e) w).map (S.gen T s (s+e)) :=
  S.gen_pair T Op.good_one (D.good_pow q hd) Op.scalar_one' (D.scalar_pow ..)
    (D.wc_one (by linarith)) (D.wc_pow q hd (by linarith)) hw.le fun f hf hc => by
      simp only [one_mul]
      exact hf.radix q hd he hc

theorem gen_pair_pow (T) {p q : Nat.Primes} (hp : p ≠ q)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hw : w = s+d+e) :
    S.gen T s w =
      (S.send (D.pow q e) (s+d) w).map (S.gen T s (s+d)) ⊔
      (S.send (D.pow p d) (s+e) w).map (S.gen T s (s+e)) :=
  S.gen_pair T (D.good_pow q he) (D.good_pow p hd) (D.scalar_pow ..) (D.scalar_pow ..)
    (D.wc_pow q he hw.ge) (D.wc_pow p hd (by linarith)) hw.le fun _ hf => hf.split hp hd he

theorem gen_cover {T} (hT : S.Module T) {p q : Nat.Primes} (hp : p ≠ q)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hw : w = s + (n+1 : ℝ)*δ) :
    S.gen T s w ≤ ⨆ i : Fin (n+1),
      (S.send (D.pow p (i.val * δ) * D.pow q ((n - (i.val : ℝ)) * δ)) (s+δ) w).map (T (s+δ)) := by
  induction n generalizing w with
  | zero =>
    have : w = s + δ := by simpa using hw
    rw [this]
    refine le_iSup_of_le 0 ?_
    simpa using hT.gen_le s (s+δ)
  | succ n ih =>
    have ww : w = s + δ + (n+1 : ℝ)*δ := by rw [hw,Nat.cast_succ]; ring
    rw [S.gen_pair_pow T hp hδ (by positivity) ww]
    apply sup_le
    · refine le_iSup_of_le 0 ?_
      simp only [Fin.val_zero, Nat.cast_zero,zero_mul, D.pow_zero, one_mul,
        Nat.cast_succ,sub_zero]
      exact Hom.map_mono _ (hT.gen_le ..)
    · refine (Hom.map_mono _ (ih rfl)).trans ?_
      rw [Hom.map_iSup]
      refine iSup_le fun i => le_iSup_of_le i.succ ?_
      let a := i.val * δ
      let b := ((n : ℝ) - i.val) * δ
      have ha : 0 ≤ a := by unfold a; positivity
      have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr
        (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)) hδ
      have hre : s + δ + (D.pow p a * D.pow q b).cost D.n ≤ s + (n+1 : ℝ)*δ := by
        have hh := (D.good_pow p ha).cost_mul_le (D.good_pow q hb)
        rw [D.cost_pow p ha, D.cost_pow q hb] at hh
        rw [show _ + (n+1 : ℝ)*δ = s + δ + (a+b) by unfold a b; ring]
        exact add_le_add_right hh _
      rw [← Hom.comp_map, ← S.send_mul (D.good_pow p hδ)
        ((D.good_pow p ha).mul (D.good_pow q hb)) (D.wc_pow p hδ (by linarith)) hre,
        ← mul_assoc, ← D.pow_add,
        show δ + a = (i.succ.val : ℝ) * δ by simp [a,add_mul,add_comm],
        show ((n+1 : ℕ) - (i.succ.val : ℝ)) * δ = b by simp [b]]

end OAI.NumberTheory.ShaFiniteness.Square
