module
public import OAI.NumberTheory.RankCircuits.EC.World

/-!
# Paying for bad-place losses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable (E : Base) (w : World)

def relief : World → ℝ
  | .inf _ => 1
  | @World.fin p _ => if p ∈ E.bad then 1 else 0

def allow (t : ℝ) : ℝ := Real.exp (E.relief w * t)

def Clear (t : ℝ) (x : ℂ) : Prop := ∀ w : World, w.v x ≤ E.allow w t

structure TwoWay (t : ℝ) (x : ℂ) : Prop where
  ne : x ≠ 0
  clear : E.Clear t x
  inv_clear : E.Clear t x⁻¹

@[simp, mist_rule] lemma relief_inf (g) : E.relief (.inf g) = 1 := rfl

lemma relief_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.relief (.fin e) = if p ∈ E.bad then 1 else 0 := rfl

@[mist_rule] lemma relief_fin_cases {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    (E.relief (.fin e) = 1 ∧ p ∈ E.bad) ∨
    (E.relief (.fin e) = 0 ∧ p ∉ E.bad) := by rw [relief_fin]; split <;> simp_all

@[mist_rule] lemma relief_cases :
    E.relief w = 1 ∨ (E.relief w = 0 ∧ Mist.Ultra w.v) := by
  cases w with
  | inf => exact .inl rfl
  | fin =>
    rw [relief_fin]; split
    · exact .inl rfl
    · exact .inr ⟨rfl,inferInstance⟩

@[mist_rule] lemma allow_cases (t) :
    (E.allow w t = Real.exp t ∧ E.relief w = 1) ∨
    (E.allow w t = 1 ∧ E.relief w = 0) := by
  rcases E.relief_cases w with h|⟨h,-⟩ <;> simp [allow,h]

@[simp] lemma allow_inf (g) (t) : E.allow (.inf g) t = Real.exp t := by simp [allow]

lemma allow_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (t) :
    E.allow (.fin e) t = if p ∈ E.bad then Real.exp t else 1 := by
  simp only [allow,relief_fin]; split <;> simp

lemma allow_pos (t) : 0 < E.allow w t := Real.exp_pos _

@[simp] lemma allow_zero : E.allow w 0 = 1 := by mist only

lemma allow_add (s t) : E.allow w (s+t) = E.allow w s * E.allow w t := by mist only

lemma allow_mono {s t} (h : s ≤ t) : E.allow w s ≤ E.allow w t := by mist only [h]

lemma one_le_allow {t} (h : 0 ≤ t) : 1 ≤ E.allow w t := by mist only [h]

lemma loss_le_allow {r t} (ht : 0 ≤ t) (h : r ≤ Real.exp t) : w.loss r ≤ E.allow w t := by
  mist only [ht,h]

end OAI.NumberTheory.RankCircuits.EC.Base
