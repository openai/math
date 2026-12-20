module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sink
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

/-- The shape used for coarse analysis. -/
structure Shape (k : Kite) (t : ℝ) : Prop where
  large : 10 ≤ t
  left : k.base.high.a = exp t
  right : k.base.high.b = 1.5 * exp t
  width : k.r = exp (-4*t)

theorem Wing.Narrow.price_eq {w : Wing} (n : w.Narrow) :
    w.p = w.high.a * w.high.mu := by
  have l : 0 < (w.L:ℝ) := by lcash only
  rw [p,n.high_a,Wing.high_mu]
  field_simp

theorem shape {t : ℝ} (ht : 10 ≤ t) {m : ℕ} (p : 0 < m) (dy : ∃ j : ℕ, m = 2^j) :
    ∃ k : Kite, Shape k t ∧ k.base.m = m ∧ k.base.L = m := by
  let b : Band := ⟨exp t, 1.5 * exp t, exp_pos _, by lcash only⟩
  have short : b.b ≤ (3/2)*b.a := by unfold b; dsimp; cash only
  obtain ⟨w,n,e,l,h⟩ := Wing.make b short p dy le_rfl (by omega)
  have price : w.p = 1/3 := by
    rw [n.price_eq,h,Band.mu]
    dsimp [b]
    field_simp; ring
  exact ⟨⟨w,n.left,n.short,exp (-4*t),exp_pos _,by lcash only [price,ht]⟩,
    ⟨ht,congrArg Band.a h,congrArg Band.b h,rfl⟩,e,l⟩

namespace Shape
variable {k : Kite} {t : ℝ} (s : Shape k t)
include s

theorem scale : k.base.L * k.base.a = exp t := by
  rw [←s.left,Wing.high_a,k.left]

theorem ends {u} (h : u ∈ Set.Icc (0:ℝ) 1) :
    |(k.wing u).high.a - exp t| ≤ exp (-2*t) ∧
    |(k.wing u).high.b - 1.5*exp t| ≤ exp (-2*t) := by
  have d : k.base.L * k.drift u ≤ exp (-2*t) := by
    rw [k.drift_eq ⟨h.1,h.2.trans (by norm_num)⟩,←mul_assoc,s.scale,s.width]
    lcash only [h.1,h.2,s.large]
  constructor
  · rw [←s.left,Wing.high_a,Wing.high_a,Kite.L,(k.endpoints _).1]
    cash only [d,(k.slow u).1]
  · rw [←s.right,Wing.high_b,Wing.high_b,Kite.L,(k.endpoints _).2]
    cash only [d,(k.slow u).1]

theorem excess {u C} (x : Batch P K) (h : (k.wing u).cost x ≤ C*t) :
    x.excess (k.wing u).high k.base.m ≤ C*k.base.L^2*exp (-t)*t := by
  rw [Wing.cost_eq,k.m,k.L,k.a] at h
  have a : 0 < k.base.a / k.base.L := by lcash only
  apply le_of_mul_le_mul_left _ a
  rw [div_mul_eq_mul_div]
  apply h.trans_eq
  conv_rhs => rw [Real.exp_neg,←s.scale]
  have l : 0 < (k.base.L:ℝ) := by lcash only
  have p : 0 < k.base.a := by lcash only
  field_simp

theorem lag_bound {D A} (d : 1 ≤ D) (a : 100*(D + rdLog K + 20) ≤ A)
    (l : log k.base.L ≤ t) :
    k.lag K D ≤ A*t := by
  have b : log (3*k.base.L/k.r) ≤ 6*t := by lcash only [l,s.width,s.large]
  unfold Kite.lag
  cash only [a,d,b,s.large]

end Shape

theorem Kite.starting_bound (k : Kite) :
    k.starting K ≤ rdLog K + 30 := by
  have b : k.base.p * log (3/k.base.p) ≤ 3 := by lcash only [log (3/k.base.p) - (3/k.base.p)]
  have p : k.base.p + 16*k.r ≤ 2 := by cash only
  unfold starting
  cash only [p,b]

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
