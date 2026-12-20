module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Fork
public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Whorl

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

def Settled (V : GRep p) := ∀ q : Nat.Primes, 3 ≤ q.val → (V.bar.here q).tr (tau q) ≠ -2

lemma odd_mild {r : LRes p q} (ho : 3 ≤ q.val) (hq : q ≠ p)
    (h : r.tr (tau q) ≠ -2) : r.Mild := by
  refine fun hs => ⟨fun w hw => ?_, h⟩
  obtain ⟨k,hk⟩ := residual_period r hw
  have c := q.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) ho)
  refine coprime_period hk ?_ (c.pow_left k)
  rcases Two.signed (det hq r (wild_le_inertia q hw)) (hs w hw) with e|e <;> simp [e]

variable {V W : GRep p} {z : QB} {d : ℚ}

lemma via_sq (hz : z^2 = d) : (via q z)^2 = d := by rw [← map_pow,hz,map_ratCast]

lemma Spin.unit_trace (h : Spin V W z) (ho : 3 ≤ q.val) (hz : z^2 = d)
    (hu : ‖(d : QL q)‖ = 1) :
    (W.bar.here q).tr (tau q) = (V.bar.here q).tr (tau q) := by
  have hv : ‖via q z‖ = 1 :=
    (sq_eq_one_iff.mp (by rw [← norm_pow,via_sq hz]; exact hu)).resolve_right
      (ne_of_gt (lt_of_lt_of_le (by norm_num) (norm_nonneg _)))
  refine congrArg Matrix.trace (h.plus ((h.sign _).resolve_right fun e => ?_))
  have t := (mem_inertia_iff q).mp (tau_mem q) _ hv.le
  rw [e,sub_eq_add_neg,← two_mul,norm_mul,norm_neg,two_red.norm_eq (two_mod ho),hv,one_mul] at t
  exact t.false

lemma Spin.fixed_here (h : Spin V W z) (hp : 3 ≤ p.val) (ho : 3 ≤ q.val)
    (hz : z^2 = q.val) (t : (V.bar.here q).tr (tau q) = -2) :
    (W.bar.here q).tr (tau q) ≠ -2 := by
  have e : tau q (via q z) = -via q z := by
    have hzeta := via_primitive q (by decide : 2 ≠ 0)
    rw [tau_root q (Nat.not_dvd_of_pos_of_lt (by decide) ho)
      (by rw [← map_pow,hz,map_natCast]), (sq_eq_one_iff.mp hzeta.pow_eq_one).resolve_left
        (hzeta.ne_one (by decide)), neg_one_mul]
  rw [Resid.tr,h.minus e,Matrix.trace_neg, ← Resid.tr,t,neg_neg]
  exact two_ne_neg hp

lemma adjust_odd (hp : 3 ≤ p.val) (V : GRep p) (hu : ∀ᶠ q in cofinite, V.Ur q) :
    ∃ W, Spun V W ∧ Settled W := by
  suffices ∀ s : Set Nat.Primes, s.Finite → ∀ V : GRep p,
      (∀ q ∉ s, 3 ≤ q.val → (V.bar.here q).tr (tau q) ≠ -2) →
      ∃ W, Spun V W ∧ Settled W by
    refine this _ (eventually_cofinite.mp hu) V fun q h _ => ?_
    have hr := (show V.Ur q from not_not.mp h).bar
    rw [Resid.tr,hr _ (tau_mem q),Two.tr_one]
    exact two_ne_neg hp
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact fun V h => ⟨V,self V,fun q => h q (Set.notMem_empty _)⟩
  | @insert q s _ _ ih =>
    intro V h
    by_cases t : 3 ≤ q.val → (V.bar.here q).tr (tau q) ≠ -2
    · refine ih V fun l hl ho => ?_
      by_cases e : l = q
      · subst l; exact t ho
      exact h l (not_or.mpr ⟨e,hl⟩) ho
    push Not at t
    obtain ⟨U,z,hz,sp⟩ := spin V (Nat.cast_ne_zero (R := ℚ) |>.mpr q.2.ne_zero)
    have h' (l : Nat.Primes) (hl : l ∉ s) (ho : 3 ≤ l.val) :
        (U.bar.here l).tr (tau l) ≠ -2 := by
      by_cases e : l = q
      · subst l
        exact sp.fixed_here hp ho (by simpa using hz) t.2
      rw [sp.unit_trace ho hz (by rw [Rat.cast_natCast]; exact norm_nat_unit l (not_dvd (Ne.symm e)))]
      exact h l (not_or.mpr ⟨e,hl⟩) ho
    obtain ⟨W,sw,st⟩ := ih U h'
    exact ⟨W,(spun_of sp).trans sw,st⟩
