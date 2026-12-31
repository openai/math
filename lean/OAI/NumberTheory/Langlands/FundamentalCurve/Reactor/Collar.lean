module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Network
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Knot
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Surface
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Optimization.Langlands
open Entangle
open scoped Matrix.Norms.Elementwise
variable {L : Type} [CompleteLattice L] [Ranked L]

structure Collar (σ : Bool) (p : ℝ) (c : Chart L (Fin 2)) (X Y H : L) : Prop where
  low {N} : c.reg N → N ≤ H ⊓ X →
    c.d (A σ) N ≤ -p * rk N
  high {V} : c.reg V → V ≤ X → H ≤ V ⊔ Y →
    c.d (A σ) V ≤ -p * (rk X - rk V)
  total (U) : c.d U X = 0

def coreBook (c : Chart L (Fin 2)) (X : L) : Book where
  mean _ := 0
  call U := cellProfit c.reg (c.d U) (bot_le (a := X))
  mass := rk X

open MeasureTheory
namespace Exchange
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → Pay}
    {σ : Bool} {p : ℝ} {c : Chart L (Fin 2)} {X J Y H : L}
    (e : Exchange σ μ h c X J Y H)
    (r : Collar σ p c X Y H)
    (m : rk X = μ.real Set.univ)
include e

private lemma knot [CutOK L] : Knot c ⊥ X J Y H :=
  ⟨e.sep,bot_le,e.sub,bot_le,e.lo,e.hi,e.regH,c.reg_bot,e.regJ,e.rkH,by rw [e.rkY,rk_bot,add_zero]⟩

private lemma big {V} (lo : patchProj X Y H ≤ V) : H ≤ V ⊔ Y := by
  have eq : (Y ⊔ X) ⊓ (H ⊔ Y) = H ⊔ Y :=
    inf_eq_right.mpr (sup_le (e.hi.trans (sup_comm ..).le) le_sup_left)
  rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm] at eq
  rw [sup_comm]
  exact le_sup_left.trans (eq.ge.trans (sup_le_sup le_rfl lo))

variable [CutOK L]
include r

private lemma nick_bound :
    p * (nick ⊥ X H + nick J Y H) ≤ 2 * (incomeBook μ h).call (A σ) 0 := by
  have a := ST.a σ
  have ha := interior_subset a
  change _ ≤ 2 * ∫ _, _ ∂μ
  rw [← e.income _ a,mul_add,two_mul]
  apply add_le_add
  · obtain ⟨rp,_,d⟩ := e.sep.symm.projection e.regH (e.hi.trans (sup_comm ..).le)
    have k := r.low (c.reg_inf e.regH e.sep.left) le_rfl
    have z := le_cp ha e.sub e.regJ e.sep.right rp
      (le_inf (e.lo.trans le_sup_left) e.sub) inf_le_right 0
    rw [nick,rk_bot,sub_zero]
    linarith [d _ ha,e.loA]
  · obtain ⟨rp,_,d⟩ := e.sep.projection e.regH e.hi
    have k := r.high rp inf_le_right (e.big le_rfl)
    have z := le_cp ha e.sub e.regJ e.sep.right (c.reg_inf e.regH e.sep.right)
      (le_inf e.lo e.sub) inf_le_right 0
    rw [e.knot.defect] at k
    linarith [d _ ha,e.loA]

private lemma capped {t} (ht : |t| ≤ p) :
    (coreBook c X).call (A σ) t ≤ (incomeBook μ h).call (A σ) t := by
  rw [abs_le] at ht
  have a := ST.a σ
  have d := e.knot.transfer (t:=t) (k:=0) (l:=0) (interior_subset a)
    (fun N g _ hi => by
      rw [zero_bill,rk_bot,sub_zero,sub_zero]
      exact sub_nonpos.mpr ((r.low g hi).trans
        (mul_le_mul_of_nonneg_right ht.1 (rk_nonneg _))))
    (fun V g lo hi => by
      rw [r.total]
      linarith [r.high g hi (e.big lo),
        mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr (rk_mono hi))])
  rw [r.total, e.income _ a] at d
  simp only [coreBook,incomeBook]
  linarith [e.loA]

include m
private lemma boosted {t} (ht : 0 ≤ t) (tp : t ≤ p) :
    (coreBook c X).put (B σ) (- (t/2)) ≤ (incomeBook μ h).put (B σ) (- (t/2)) +
      ST.δ * (coreBook c X).bill (y σ) t := by
  have b := ST.b σ
  obtain ⟨d0,d1⟩ := ST.δ_bound
  have small : ST.δ*t+t/2 ≤ p := by linarith [mul_le_mul_of_nonneg_right d1 ht]
  have de (N : L) : c.d (B σ) N = c.d (A σ) N + ST.δ * c.d (y σ) N := by
    rw [ST.b_eq,c.d_add,c.d_smul]; rfl
  have net {W} := le_cp (W:=W) (ST.y0 σ) e.knot.x c.reg_bot e.sep.left
  have tr := e.knot.transfer (t:= - (t/2)) (k:=ST.δ * (coreBook c X).call (y σ) t)
    (l:=ST.δ * (coreBook c X).put (y σ) (-t)) (interior_subset b)
    (fun N g _ hi => by
      have k := net g bot_le (hi.trans inf_le_right) t
      rw [zero_bill,rk_bot] at k
      rw [zero_bill,rk_bot,de]
      simp only [coreBook]
      linear_combination r.low g hi + ST.δ * k + mul_le_mul_of_nonneg_right small (rk_nonneg N))
    (fun V g lo hi => by
      have k := net g bot_le hi (-t)
      rw [zero_bill,rk_bot] at k
      rw [r.total,de]
      simp only [Book.put,coreBook]
      have z : ST.δ*t - t/2 ≤ p := by linarith
      linear_combination r.high g hi (e.big lo) + ST.δ * k +
        mul_le_mul_of_nonneg_right z (sub_nonneg.mpr (rk_mono hi)))
  have w := e.loB
  rw [e.total] at w
  rw [e.income _ b,r.total] at tr
  simp only [Book.bill,Book.put,coreBook,incomeBook,m] at tr ⊢
  linear_combination tr + w

lemma trade : ∃ τ nick,
    Trade σ p (coreBook c X) (incomeBook μ h) τ nick := by
  let τ := c.deg H - c.deg J
  have pay U : τ U = c.d U H - c.d U J := rfl
  refine ⟨τ,_,add_nonneg e.knot.nick_nn e.knot.symm.nick_nn,
    e.nick_bound r, sub_nonneg.mpr e.loA, ?_, ?_, ?_, e.capped r, e.boosted r m⟩
  · rw [pay]
    have w := e.loB
    rw [e.total] at w
    exact le_sub_iff_add_le'.mpr w
  · intro U h t u z
    have w := e.knot.transfer_tail (interior_subset h) z
    rw [r.total,zero_bill,rk_bot,e.income U h] at w
    simp only [pay,Book.bill,Book.put,coreBook,incomeBook]
    linear_combination w
  · intro U h t u z
    have w := e.knot.symm.transfer_tail (interior_subset h) z
    simp only [zero_bill,e.total,e.rkY,e.rkH,m,e.income U h] at w
    simp only [pay,Book.bill,Book.put,coreBook,incomeBook]
    linear_combination w

end Exchange
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
