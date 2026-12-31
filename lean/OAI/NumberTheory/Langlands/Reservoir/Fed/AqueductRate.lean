module
public import OAI.NumberTheory.Langlands.Reservoir.Aqueduct
public import OAI.NumberTheory.Langlands.Reservoir.ReservoirCost
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.Price.Mass

/-! Phase bounds and debit for the attachment. -/

public section
namespace OAI.NumberTheory.Langlands.Reservoir.Fed
open _root_.CategoryTheory DG

variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]
  {E : DGCat.{0}} [Stable E] {m : Feed U P w E} {Q : Price E.triCat} {p : ℝ} {z : ℂ}
  (s : Fed m Q p z)

local notation "j" => Db.up (basin U P w)

theorem up_icc {a b : ℝ} (h : ∀ X, Q.Icc a b (m.top X)) (M) :
    Q.Icc a b (s.L.obj ((j).obj M)) := by
  constructor
  · refine up_ge (Q := Q.toCuts) s.L.exact ⟨p, fun M ↦ Q.high_ge (s.sent M).1⟩ ?_ M
    intro X t ht
    exact Q.high_iso ((h X).1 ht) (s.streamIso X)
  · exact up_low (Q := Q.toCuts) s.L.exact ⟨_, fun M ↦ (s.sent M).2⟩
      (fun X ↦ Q.low_iso (h X).2 (s.streamIso X)) M


theorem mass_bound {a d c : ℝ} (hd : 0 < d) (d2 : d ≤ 1/2)
    (h : ∀ X, Q.Icc (a+d) (a+1-d) (m.top X))
    (hc : turnIm a z ≤ Real.sin (Real.pi*d) * c) :
    ∀ X, Q.mass (s.L.obj X) ≤ c * (effPrice U P w).mass X := by
  have t : E.triCat.Tariff Q.mass :=
    ⟨fun _ _ ↦ Q.mass_susp, fun _ _ _ ↦ Q.mass_triangle⟩
  refine cost_up (t.map s.L.exact) ?_
  intro M
  have e := Q.sin_mass_le hd d2 (s.up_icc h M)
  rw [s.up_charge, turnIm_smul] at e
  have pos := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hd) (by
    exact (mul_lt_of_lt_one_right Real.pi_pos (by linarith)))
  refine le_of_mul_le_mul_left ?_ pos
  rw [← mul_assoc, mul_comm _ (len _ M)]
  exact e.trans (mul_le_mul_of_nonneg_left hc ((len _).nonneg M))

end OAI.NumberTheory.Langlands.Reservoir.Fed
