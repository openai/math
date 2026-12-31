module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch

/-! # Cost bound at each scale via voltage bounds -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}

abbrev size (S : FieldSetup F) : S.clock.Panel → ℕ
  | .inl _ => S.n
  | .inr i => S.aux.dim i + 1

namespace Canopy

variable {q : l.Quake} {s : Bool} {D : Type} {x : D → q.String s} {c : Canopy x}

lemma Good.abs_volt (h : c.Good P N) (hp : 0 ≤ P) (d : D) (i) :
    |c.volt d i| ≤ size S i * P := by
  cases i <;> exact Step.voltage_le _ _ ((h.face _).clean d).pole hp

lemma Accent.abs_le {f ξ} (h : c.Accent X P r N f ξ) (hr : 0 ≤ r) (z) (i) :
    |ξ z i| ≤ size S i * r := by
  obtain ⟨i,rfl⟩ := (q.arr s).panelEquiv.surjective i
  obtain ⟨_,_,e⟩ := h.face i
  obtain ⟨_,_,t,v⟩ := e z
  have b := t.voltage_le hr
  rw [v,Stroke.voltage,add_sub_cancel_left] at b
  cases i <;> exact b

end Canopy

variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {v : Venue l y} {c : Camp v Z}

noncomputable def level (w : Arrays S Z) : ℝ :=
  ∑ k, ∑ s, ∑ i, |w k s i| * size S i


lemma level_nonneg (w : Arrays S Z) : 0 ≤ level w := by
  unfold level
  positivity

lemma continuous_level : Continuous (level (S := S) (Z := Z)) := by
  unfold level
  fun_prop

lemma level_zero : level (S := S) (Z := Z) 0 = 0 := by simp [level]

lemma cost_abs (w : Arrays S Z) {v : Arrays S Z} {r : ℝ}
    (h : ∀ k s i, |v k s i| ≤ size S i * r) :
    |cost w v| ≤ level w * r := by
  simp only [cost,level,Finset.sum_mul]
  iterate 3
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h ..) (abs_nonneg _)

lemma cost_sub_left (w w' v : Arrays S Z) : cost (w-w') v = cost w v - cost w' v := by
  simp [cost,sub_mul,Finset.sum_sub_distrib]

lemma Camp.Good.cost_le (h : c.Good P N) (hp : 0 ≤ P) (w : Arrays S Z) (d : c.D) :
    |cost w (c.volt d)| ≤ level w * P :=
  cost_abs w fun _ _ => (h ..).abs_volt hp d

lemma Camp.Accent.cost_le {f ξ} (h : c.Accent X P r N f ξ) (hr : 0 ≤ r) (w : Arrays S Z) (z) :
    |cost w (ξ z)| ≤ level w * r :=
  cost_abs w fun _ _ => (h.slot ..).abs_le hr z

end OAI.NumberTheory.Langlands.LatticeModifications.Gale

