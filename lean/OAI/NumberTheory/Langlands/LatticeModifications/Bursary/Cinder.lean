module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Agreement
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder

/-! Renewed readings give `Cinder` and comparison coupons. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bursary

open PIT Supply
open WhFull.Impeller (Cinder Gleam Fleck)

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : Station I} {x y : Qty} {m : I → Marker} {P Q : Plate p} {r : ℚ}

theorem gentle_of_fleck {A : I → Tokens} (w : s.F.White y)
    (a : Fleck {s with pad := r} x (fun c => (y c : ℝ)) m A) :
    Gentle s y m A where
  white := w
  current := a.width.current
  nonneg := a.width.le.mono fun _ h => a.white.nonneg.trans h
  tendsto := tendsto_pi_nhds.mpr fun c =>
    Rat.isEmbedding_coe_real.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mp a.limit c)
  allowed := a.allowed
  spare := a.spare
  marked := a.marked
  gate := a.gate

theorem Renewal.cinder (h : Renewal s y P Q) (w : s.F.White y) :
    Cinder {s with pad := r} x (fun c => (y c : ℝ)) m Q := by
  intro A D _ a _ f n u v g c b t l k
  exact h.pays g (gentle_of_fleck w a) ⟨n,u,v⟩ ⟨f.disj,f.before⟩ c b t l k

theorem Renewal.gleam (h : Renewal s y P Q) :
    Gleam {s with pad := r} y (fun c => (y c : ℝ)) m P Q := by
  intro A a t u
  exact h.strict (gentle_of_fleck a.white a) a.width.le t t u u

theorem Agrees.gleam [Serre.Available.{0}] (h : Agrees s y P Q) (w : s.F.White y)
    (b : s.Adjusted) :
    Gleam {s with pad := r} x (fun c => (y c : ℝ)) m P Q := by
  intro A a t u
  exact h.signed b (gentle_of_fleck w a) u

end OAI.NumberTheory.Langlands.LatticeModifications.Bursary
