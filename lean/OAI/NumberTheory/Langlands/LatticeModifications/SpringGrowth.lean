module

public import OAI.NumberTheory.Langlands.LatticeModifications.DuctFactor
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Signet growth along funded coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace WildSpring

open Wall Polynomial
variable {G : Ground} {K : FieldOver G}


open Filter

lemma lock_deepen {s : unitBall K.K} (hs : s ≠ 0) (hs' : ‖s‖ < 1)
    {z q n} (h : lockAt K z s q n) (hv : q.eval 0 = 0)
    (D : ℝ) (w : K.Spring) :
    ∀ᶠ k in atTop, Signet.reachesParam K s (w.t k) →
      ∃ q' n', lockAt K z (w.t k) q' n' ∧ q'.eval 0 = 0 ∧
        (D : WithTop ℝ) ≤ through (-Real.log ‖w.t k‖) n' ∧
        through (-Real.log ‖s‖) n ≤ through (-Real.log ‖w.t k‖) n' := by
  cases n with
  | none =>
    exact .of_forall fun k hk =>
      let ⟨b,hb⟩ := Branch.of_reaches hs hs' (w.small k) hk
      ⟨_,b.stretch none,lock_branch hb (w.small k) h,by rw [eval_comp,b.f_zero,hv],
        show _ ≤ (⊤ : WithTop ℝ) from le_top,le_rfl⟩
  | some n =>
    have hp := norm_pos_iff.mpr hs
    have hd := neg_pos.mpr (Real.log_neg hp hs')
    set d := -Real.log ‖s‖
    obtain ⟨m,hm⟩ := exists_nat_gt (max (D/d) n.val)
    obtain ⟨hm,hn⟩ := max_lt_iff.mp hm
    have mn := Nat.cast_lt.mp hn
    obtain ⟨x,hx⟩ := h
    filter_upwards [w.eventually x (pow_pos hp m)] with k h
    intro hk
    obtain ⟨p,hp'⟩ := h
    obtain ⟨b,hb⟩ := Branch.of_reaches hs hs' (w.small k) hk
    let r : ℕ+ := ⟨m, n.pos.trans mn⟩
    have dvd : Precision.power (w.t k) (b.stretch (some r)) ∣ x - aeval (w.t k) p := by
      change w.t k ^ (b.e.val*m) ∣ _
      rw [unitBall.dvd_iff_norm_le,norm_pow,pow_mul,← hb.norm (w.small k)]
      exact hp'.le
    obtain ⟨y,hy⟩ := dvd
    refine ⟨q.comp b.f + b.f ^ n.val * p,b.stretch (some r),⟨s^n.val*y,?_⟩,?_,?_,?_⟩
    · rw [hx]
      congr 2
      rw [map_add,map_mul,map_pow,aeval_comp,hb,Precision.power,
        sub_eq_iff_eq_add.mp hy]
      ring
    · rw [eval_add,eval_comp,eval_mul,eval_pow,b.f_zero,hv,zero_pow n.pos.ne',zero_mul,zero_add]
    · rw [← hb.through_eq (w.small k)]
      exact WithTop.coe_le_coe.mpr ((div_lt_iff₀' hd).mp hm).le
    · rw [← hb.through_eq (w.small k)]
      exact WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hn.le hd.le)

lemma reaches_self (s : unitBall K.K) : Signet.reachesParam K s s :=
  ⟨X, (aeval_X _).symm⟩

lemma eventually_reaches {s : unitBall K.K} {w : K.Spring} {i}
    (h : Signet.reachesParam K s (w.t i)) :
    ∀ᶠ k in atTop, Signet.reachesParam K s (w.t k) := by
  obtain ⟨f,hf⟩ := h
  filter_upwards [eventually_ge_atTop i] with k hk
  obtain ⟨g,hg⟩ := w.reaches hk
  exact ⟨f.comp g,by rw [aeval_comp,← hg,hf]⟩

end WildSpring

open Wall
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type}

open Filter WildSpring

lemma Signet.grow [Finite I] {b : Signet l I} {z} (hz : b.Fits z)
    {w : l.field.Spring} {i} (hi : reachesParam l.field b.t (w.t i)) (D : ℝ) :
    ∀ᶠ k in atTop, ∃ b' : Signet l I,
      b'.t = w.t k ∧ b.Duct b' ∧ b'.Fits z ∧ ∀ i j, D ≤ b'.radius i j := by
  have h := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    lock_deepen b.nonzero b.small (hz i j) (b.vanish i j) D w
  filter_upwards [eventually_reaches hi,h] with k hk hh
  choose q n hq hv hd hr using fun i j => hh i j hk
  exact ⟨⟨_,w.nonzero k,w.small k,q,hv,n⟩,rfl,⟨hk,⟨_,hz,hq⟩,hr⟩,hq,hd⟩

end OAI.NumberTheory.Langlands.LatticeModifications
