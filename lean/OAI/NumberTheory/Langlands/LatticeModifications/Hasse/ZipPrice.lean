module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price

/-! # A priced pair gives a meter zip -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse

open MeterTree

variable {p : ℕ} [Fact p.Prime] {D b n : ℕ}

theorem tilt_cost (p : ℕ) [Fact p.Prime] :
    Cost (fun x : unitBall (Tilt p (Cp p)) => -Real.log ‖x‖) where
  nonneg {x} _ := neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) x.property)
  mul hx hy := by rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx)
                        (norm_ne_zero_iff.mpr hy), neg_add]

theorem Pair.Price.portico {x : Pair p D n (unitBall (Tilt p (Cp p)))} {s : Sig b n}
    (P : x.Price s (fun y => -Real.log ‖y‖)) (i j) :
    Portico (P.graph.C i j.castSucc).sub (x.rail b j.succ).sub
        (P.graph.C i j.succ).sub (P.graph.U i j).sub LinearMap.id
        (s.rank (s.go i j)) (P.budget.fee i j) where
  enter z := P.graph.enter i j z.property
  coords := by
    let B := P.bill i j
    exact ⟨⟨_, B.src.surj, (P.graph.C_step i j).le, B.src.ker⟩,
      ⟨_, B.tgt.surj, (P.graph.U_step i j).le, B.tgt.ker⟩,
      _, fun z => (B.compat z).symm, B.det_ne, B.cost⟩

theorem Pair.Price.zip {W : Glass p n} {s : Sig b n}
    (P : (basePair D W).Price s (fun y => -Real.log ‖y‖))
    (h : (basePair D W).Margin b) :
    Zip D W (Tape.read s) (Tape.write s P.budget.fee) :=
  ⟨h, s, _, _, rfl, rfl, P.portico⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
