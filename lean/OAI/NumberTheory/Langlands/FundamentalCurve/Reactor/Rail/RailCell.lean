module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Rail
import OAI.NumberTheory.Langlands.FuelProfit
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace Rail

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {c : Chart L (Fin 2)} {U : Test₂} {p : ℝ} {n : ℕ}
    {F : FlagChain L n} {T : Fin (n+1) → L}
    (r : Rail c U p F T) {t a : ℝ}


def start (j : Fin n) (x : ℝ) := if j.castSucc = 0 then x else 0
def stop (j : Fin n) (x : ℝ) := if j.succ = Fin.last n then x else 0

def loss (F : FlagChain L n) (T : Fin (n+1) → L) (j) (x : L) :=
  gap x (T j.castSucc) - gap (F.lo j) (T j.castSucc)

def lapse (F : FlagChain L n) (T : Fin (n+1) → L) (j) (x : L) :=
  gap (T j.succ) x - gap (T j.succ) (F.hi j)

private lemma step {p t a d y w : ℝ} (ht : p ≤ t) (ha : a ≤ p)
    (h : d + p*y ≤ 2*p*w) (l : 0 ≤ w) (u : w ≤ y) :
    d + a*y ≤ (a+t)*w := by
  linarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right ht l]

include r

lemma low_cell (ht : p ≤ t) (ha : a ∈ Icc (-t) p) (j)
    {x} (h : c.reg x) (hx : F.lo j ≤ x) :
    c.d U x - c.d U (F.lo j) + a * (rk x - rk (F.lo j)) ≤
      (a+t)*loss F T j x + start j (rawProfit c.reg (c.d U) t + (a+t)*rk (T 0)) := by
  unfold start loss
  split
  next e =>
    have b := (c.raw r.valid).net_le h t
    simp [FlagChain.lo,e,gap]
    linarith [mul_le_mul_of_nonneg_left
      (show rk (x ⊓ T 0) ≤ rk (T 0) from rk_mono inf_le_right)
      (show 0 ≤ a+t by linarith [ha.1])]
  next e =>
    rw [add_zero]
    apply step ht ha.2
    · have g := r.guide _ e (Fin.castSucc_lt_last j).ne x h
      unfold urge at g
      rw [← FlagChain.lo] at g
      linarith
    · exact sub_nonneg.mpr (gap_mono_left hx _)
    · have b := gap_triangle x (F.lo j) (T j.castSucc)
      unfold gap at b ⊢
      rw [inf_eq_right.mpr hx] at b
      linarith

lemma high_cell (last : T (Fin.last _) = ⊤)
    (ht : p ≤ t) (ha : a ∈ Icc (-t) p) (j)
    {x} (h : c.reg x) (hx : x ≤ F.hi j) :
    c.d U x - c.d U (F.hi j) + a * (rk (F.hi j) - rk x) ≤
      (a+t)*lapse F T j x + stop j (rawPut c.reg (c.d U) (-t)) := by
  unfold stop lapse
  split
  next e =>
    have b := (c.raw r.valid).net_le h (-t)
    simp [FlagChain.hi,e,last,gap,rawPut]
    linarith
  next e =>
    rw [add_zero]
    apply step ht ha.2
    · have g := r.guide _ (Fin.succ_ne_zero j) e x h
      unfold urge at g
      rw [← FlagChain.hi] at g
      unfold gap at g ⊢
      rw [inf_comm _ x,inf_comm _ (F.hi j)]
      linarith
    · exact sub_nonneg.mpr (gap_anti_right hx _)
    · have b := gap_triangle (T j.succ) (F.hi j) x
      unfold gap at b ⊢
      rw [inf_eq_right.mpr hx] at b
      linarith

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
