module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Alert
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.LabClock
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic

/-!
# Rays at the desk

Calmness, and the conclusion sought from the desk argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest

open Sight _root_.Filter

variable {r : Run} {X : GradeSeq.{0,0} UFrame.omega}
  {M : ∀ i, Signals (r.Page i) (X.sys i)}
  (m : Manifest r M)

variable (w : ℕ → PosReal) {ι : ℕ → Type}

theorem rate_eq (i) : ((m.desk w).P i).rate = (r.divisor i)⁻¹ := m.rate w i

theorem len_one (i) : len _ ((m.desk w).X i) = 1 := (m.views w).unit i

theorem calm {x : ∀ i, ι i → BookPoint (r.Page i)}
    (h : ∀ i j, (x i j).energy ≤ Real.log (Nat.card (r.Page i))) :
    (m.desk w).Calm x := by
  obtain ⟨B,hB⟩ := exists_gt (Fintype.card r.C.I : ℝ)
  refine .of_energy (A := B) ((r.lim_page.eventually (ge_mem_nhds hB)).mono fun i hi j => ?_)
  refine (mul_le_mul_of_nonneg_left (h i j) (Panel.rate_nonneg _)).trans ?_
  rw [m.rate_eq, ← div_eq_inv_mul]
  exact hi

theorem calm_point (x : ∀ i, ι i → Reading (r.Page i)) :
    (m.desk w).Calm (fun i j => (x i j).point) := by
  refine m.calm w fun i j => ?_
  rw [Reading.energy_point, ← sub_nonneg, ← Reading.energy_negPoint]
  exact BookPoint.energy_nonneg _

theorem calm_neg (x : ∀ i, ι i → Reading (r.Page i)) :
    (m.desk w).Calm (fun i j => (x i j).negPoint) := by
  refine m.calm w fun i j => ?_
  rw [Reading.energy_negPoint, ← Reading.energy_point]
  exact sub_le_self _ (BookPoint.energy_nonneg _)

theorem mild_point (x : ∀ i, Reading (r.Page i)) :
    (m.desk w).Mild (fun i => (x i).point) :=
  (m.calm_point w (fun i (_ : Unit) => x i)).mild (fun _ => ())

theorem mild_neg (x : ∀ i, Reading (r.Page i)) :
    (m.desk w).Mild (fun i => (x i).negPoint) :=
  (m.calm_neg w (fun i (_ : Unit) => x i)).mild (fun _ => ())

def play : m.bay.Rays (m.desk w).Flag where
  pos θ f := (m.desk w).eval (m.high w θ) (fun i j => (f i j).point)
  neg θ f := (m.desk w).eval (m.high w θ) (fun i j => (f i j).negPoint)

/-- Our desk goal for a manifest: Alert with the state at width zero
(meaning W₀, the widest). -/
structure Cashbox : Prop where
  masks (w : ℕ → PosReal) (θ : r.C.Ax → r.Ship) (h : ∀ k, m.bay.Resident w (θ k))
      (j : Fin r.C.amp) (s : Bool)
      (a : r.C.Ax → (i : ℕ) → m.bay.Mark i → r.C.Ax → (r.P.sheet s).O)
      (ha : ∀ k i j, r.c.Prim s (a k i j) k)
      (z : (m.desk w).Flag) :
    2 * ∑ k, pairing z ((m.play w).pos (θ k) (m.bay.masks j s a ha k)) ≤
      dist z 0 ^ 2 + (r.P.d : ℝ)^2
  funds : ∃ x, Bay.Funded (m.play m.W₀) x

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Manifest
