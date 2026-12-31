module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pulses

/-!
# Pressure endpoints
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open Slide Filter Topology

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
  {K : Kite M ι L} {n : ℕ}
variable {G F : FlagChain L n} {C : ∀ i, G.Cell i} {J : ∀ i, F.Cell i}
variable {p q : Price n} {i : Fin n} {A B R η δ ε l : ℝ}
variable {x : M.Probe ι} {Y : M.Sq ι}

lemma pressure_whole (G : FlagChain L n) (d : Degree L) (p : Price n) :
    d.total - Kite.sales (rk ∘ G.cut) p ≤ G.pressure d p := by
  have h := G.le_pressure_real d p d.top_ne_bot
  simp only [Flag_charge,top_inf_eq] at h
  exact h

lemma pressure_high [CutOK L] (G : FlagChain L n) {d : Degree L}
    (h : ∀ u, d u ≤ 0) (hp : ∀ i, 0 ≤ p i) :
    G.pressure d p = 0 := by
  refine le_antisymm (G.pressure_le_real _ _ (fun u hu => ?_)) (G.pressure_nonneg ..)
  have c := G.charge_mono p hp (bot_le (a := u))
  rw [G.charge_bot] at c
  rw [sub_nonpos]
  refine le_trans ?_ c
  rw [← EReal.coe_le_coe_iff,d.coe_of_ne_bot hu,EReal.coe_zero]
  exact h u

lemma pressure_low [CutOK L] (G : FlagChain L n) {d : Degree L} {s : ℝ}
    (h : d.profit s = d.total - s*rk (⊤ : L))
    (hp : ∀ i, p i ≤ s) :
    G.pressure d p = d.total - Kite.sales (rk ∘ G.cut) p := by
  refine le_antisymm ?_ (pressure_whole ..)
  let q : Price n := fun _ => s
  rw [← G.pressure_const] at h
  have a := G.pressure_sub_le d p q
  have b : (∑ i, max (q i - p i) 0 * G.mass i) =
      s* rk (⊤ : L) - Kite.sales (rk ∘ G.cut) p := by
    rw [← G.sum_mass,Finset.mul_sum,Kite.sales, ← Finset.sum_sub_distrib]

    exact Finset.sum_congr rfl fun i _ => by rw [max_eq_left (sub_nonneg.mpr (hp i)),sub_mul]; rfl
  rw [b, h] at a
  linarith

lemma sales_walk (y r z : Fin (n+1) → ℝ) (hp : Box R p) (pR : 0 ≤ R)
    {h η : ℝ} (hh : 0 ≤ h) (hη : 0 ≤ η) (ey : y 0 = 0) (er : r 0 = 0) (ez : z 0 = 0)
    (lower : ∀ k, h*(y k - η) ≤ z k - r k)
    (upper : z (Fin.last n) - r (Fin.last n) ≤ h*(y (Fin.last n) + η)) :
    Kite.sales z p - Kite.sales r p ≤ h*(Kite.sales y p + 5*R*η) := by
  rw [sales_jump z _ R,sales_jump r _ R,sales_jump y _ R,ey,er,ez]
  have m :
      (∑ i, jump p R i * (z (Fin.last n) - z i.castSucc)) -
      (∑ i, jump p R i * (r (Fin.last n) - r i.castSucc)) ≤
      h * (∑ i, jump p R i * (y (Fin.last n) - y i.castSucc)) +
      (2*R)*(2*h*η) := by
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (jump_total hp pR) (by positivity)))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have w := ascend_box hp le_rfl i
    linarith only [mul_le_mul_of_nonneg_left upper w, mul_le_mul_of_nonneg_left (lower i.castSucc) w]

  linarith only [m,mul_le_mul_of_nonneg_left (lower (Fin.last n)) pR]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
