module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Wail
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ball
public import OAI.NumberTheory.RankCircuits.LT.Theta.Flute.Conductor
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K (some p))

open IsUltrametricDist

def bell : t.J v → ℂ := (Metric.closedBall 0 1).indicator 1

lemma bell_def (x : t.J v) : t.bell v x = if ‖x‖ ≤ 1 then 1 else 0 := by
  simp [bell,Set.indicator_apply]

lemma bell_ne {x : t.J v} : t.bell v x ≠ 0 ↔ ‖x‖ ≤ 1 := by simp [bell_def]

lemma reed_bell : t.Reed v (t.bell v) :=
  t.reed_ind v (isCompact_closedBall ..) (isOpen_closedBall _ one_ne_zero)

lemma whirl_bell (gp : Good L p) {y : t.J v} (hy : t.whirl v 1 (t.bell v) y ≠ 0) :
    ‖y‖ ≤ 1 := by
  have period (z : t.J v) (hz : ‖z‖ ≤ 1) (x : t.J v) : t.bell v (x+z) = t.bell v x := by
    have h := (disk 1 zero_le_one).add_mem_cancel_right
      (x:=z) (y:=x) (show z ∈ Metric.closedBall 0 1 by simpa)
    change x + z ∈ Metric.closedBall 0 1 ↔ x ∈ Metric.closedBall 0 1 at h
    simp only [Metric.mem_closedBall, dist_zero_right] at h
    simp [bell_def,h]
  have test (z : t.J v) (hz : ‖z‖ ≤ 1) : v.ψ (t.cross v y z) = 1 := by
    rw [← ping_shift one_ne_zero]
    exact ping_period hy _ (period _ (by rw [norm_ι_mul,norm_neg,norm_one,one_mul]; exact hz))
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun w => (gp.conductor _ _).mp (t.test_cross v y 1 test w)

lemma chirp_int {x : t.J v} (hx : ‖x‖ ≤ 1) {a : v.F} (ha : ‖a‖ ≤ 1) :
    t.chirp v a x = 1 := by
  apply v.ψ_of_norm_le_one
  rw [norm_mul]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ha (norm_nonneg _) ((t.norm_q_le v x).trans (pow_le_one₀ (norm_nonneg _) hx))

lemma Law.ring {t : Duet K L} {v : Spot K (some p)} {F : GL2 v.F → t.J v → ℂ}
    {d : v.Fˣ} (h : t.Law v d F) (st : ∀ a, ‖a‖ ≤ 1 → Still F a)
    (g : GL2 v.F) (hg : g ∈ v.ballG) : F g = F 1 := by
  have main (g : GL2 v.F) (hg : g ∈ v.ballG) (hd : ‖g.d‖ = 1) : F g = F 1 := by
    obtain ⟨-,-,hc,-,ht⟩ := Spot.mem_ballG.mp hg
    let z := (1-g.c) / g.d
    let y := 1-g.d
    have zy : ‖y‖ ≤ 1 := by
      simpa [y,sub_eq_add_neg,hd] using norm_add_le_max 1 (-g.d)
    have zz : ‖z‖ ≤ 1 := by
      simp only [z,norm_div,hd,div_one,sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (by simpa)
    have ab := Spot.mem_ballG.mp (v.ballG.mul_mem
      (v.ballG.mul_mem hg (Spot.lower_mem_ballG.mpr zz)) (Spot.upper_mem_ballG.mpr zy))
    refine h.clear g 1 z y ?_ (by dsimp [y]; ring) (st _ zz) (st _ zy)
      (st _ (by simp)) (st _ (by rw [norm_div,ht,div_one]; exact ab.2.1))
    dsimp only [z]
    rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero))]
    ring
  obtain ⟨ha,hb,hc,hd,ht⟩ := Spot.mem_ballG.mp hg
  rcases hd.eq_or_lt with e | e
  · exact main g hg e
  have ad : ‖g.a * g.d‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt e
  have c : ‖g.c‖ = 1 := by
    by_contra ne
    have bc : ‖-(g.b * g.c)‖ < 1 := by
      rw [norm_neg,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt (lt_of_le_of_ne hc ne)
    rw [val_det,sub_eq_add_neg] at ht
    exact (norm_add_le_max .. |>.trans_lt (max_lt ad bc)).ne ht
  let x := (1-g.d)/g.c
  have xx : ‖x‖ ≤ 1 := by
    simp only [x,norm_div,c,div_one,sub_eq_add_neg]
    exact (norm_add_le_max ..).trans (by simpa)
  rw [← (st x xx).1 g]
  apply main _ (v.ballG.mul_mem hg (Spot.upper_mem_ballG.mpr xx))
  simp only [mul_d,upper_b,upper_d,mul_one,x]
  rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mp (by rw [c]; exact one_ne_zero)),
      sub_add_cancel,norm_one]

abbrev clang := t.wail v (t.bell v)

variable [CFT.Post]

lemma law_clang : t.Law v 1 (t.clang v) := (t.reed_bell v).law

lemma clang_int (gp : Good L p) (g : GL2 v.F) (hg : g ∈ v.ballG) :
    t.clang v g = t.bell v := by
  have st (a : v.F) (ha : ‖a‖ ≤ 1) : Still (t.clang v) a := by
    apply (t.law_clang v).still
    · simp only [clang,wail_one,Units.val_one,div_one]
      exact fun _ h => t.chirp_int v ((t.bell_ne v).mp h) ha
    · simp only [clang,wail_one,Units.val_one,div_one]
      exact fun _ h => t.chirp_int v (t.whirl_bell v gp h) (by simpa)
  rw [(t.law_clang v).ring st g hg]
  exact t.wail_one ..

lemma lift_unit (gp : Good L p) (a : v.Fˣ) (ha : ‖a.val‖ = 1) :
    ∃ u : (t.J v)ˣ, t.qU v u = a ∧ ∀ w, ‖u.val w‖ = 1 := by
  obtain ⟨w⟩ := t.over_nonempty v
  obtain ⟨x,h,z⟩ := CFT.Post.unit t.toFlight w.property gp a ha
  refine ⟨t.pickU v w (Units.mk0 x (norm_ne_zero_iff.mp (by simp [z]))),
    Units.ext ((t.q_pick v w x).trans h), ?_⟩
  intro y
  change ‖t.pick v w x y‖ = 1
  by_cases e : y = w
  · rw [e,pick_self,z]
  · rw [t.pick_ne v e,norm_one]

lemma clang_right (gp : Good L p) (k : GL2 v.F) (hk : k ∈ v.ballG)
    (u : (t.J v)ˣ) (hu : t.qU v u = det k) (z : ∀ w, ‖u.val w‖ = 1)
    (g : GL2 v.F) (x : t.J v) :
    t.clang v (g*k) (u.val * x) = t.clang v g x := by
  have a := t.law_clang v
  have b := (a.right k).scale u (b:=1) (by rw [hu,one_mul,mul_one])
  refine congrFun (congrFun (b.uniq a ?_) g) x
  funext y
  simp only [one_mul,t.clang_int v gp k hk,t.clang_int v gp 1 v.ballG.one_mem,
    bell_def,pi_norm_le_iff_of_nonneg zero_le_one, Pi.mul_apply,norm_mul,z,one_mul]

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
