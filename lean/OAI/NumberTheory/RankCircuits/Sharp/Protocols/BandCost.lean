module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Wings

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

/-- Edge is half a binary entropy cost. -/
theorem edge (b : Band) :
    b.edge ≤ b.mu * ((1 + log (1/(b.a*b.mu))) / 2) := by
  have e : b.a⁻¹ - b.b⁻¹ = b.mu := rfl
  have e₂ : log (1/(b.a*b.mu)) = log b.a⁻¹ - log b.mu := by lcash only
  rw [e₂,Band.edge]
  have f : log b.a⁻¹ - log b.b⁻¹ ≤ b.a⁻¹ / b.b⁻¹ - 1 := by lcash only
  have g : b.b⁻¹ * (log b.a⁻¹ - log b.b⁻¹) ≤ b.mu := by
    rw [←e]
    lcash only [f]
  cash only [g,e]


@[scoped cash_rule rhs]
theorem gaussian : 0 ≤ HR.gaussianVol ∧ HR.gaussianVol ≤ 3 := by
  unfold HR.gaussianVol
  constructor <;> lcash only [two_le_pi,pi_le_four]

theorem ell_one (b : Band) (r : b.b ≤ 2*b.a) : b.ell ≤ 1 := by
  unfold Band.ell
  lcash only [r]

theorem target (b : Band) (r : b.b ≤ 2*b.a) :
    b.target K ≤ b.mu * (rdLog K / 2 + 2 * log (3 / (b.a*b.mu))) := by
  rw [Band.target]
  apply (add_le_add_right (edge b) _).trans
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ b.mu_pos.le
  have pi : 0 ≤ log (2*π) := by lcash only [two_le_pi]
  have wt : wt K * b.ell ≤ 1 := by unfold DeskTheory.wt; lcash only [ell_one b r]
  lcash only [pi,wt,one_half_lt_eulerMascheroniConstant,band_ell b,ell_one b r]

theorem coarse_target (b : Band) (r : b.b ≤ 2*b.a) :
    b.a * b.target K ≤ rdLog K / 2 + 10 := by
  apply (mul_le_mul_of_nonneg_left (target b r) b.pos.le).trans
  have h : b.a*b.mu ≤ 1 := (band_ell b).1.trans (ell_one b r)
  rw [←mul_assoc]
  generalize hp : b.a*b.mu = p at h ⊢
  have pp : 0 < p := hp ▸ mul_pos b.pos b.mu_pos
  have t : p * log (3/p) ≤ 3 := by lcash only [pp, log (3/p)-(3/p)]
  cash only [t,h]


variable (t : Wing)
theorem Wing.ratio : t.b.b ≤ 2*t.b.a := by cash only [span t]

theorem Wing.target {p : ℝ} (pos : 0 < p) (small : p ≤ 1) (lo : p ≤ t.p) :
    t.a * t.b.target K ≤ t.p * (rdLog K / 2 + 4 * log (3/p)) := by
  apply (mul_le_mul_of_nonneg_left (Protocols.target t.b t.ratio) t.scale.freq.le).trans
  rw [←mul_assoc,←Wing.p]
  apply mul_le_mul_of_nonneg_left _ (price t).1.le
  have h : p ≤ 2 * (t.b.a*t.b.mu) := by
    apply lo.trans
    rw [Wing.p]
    cash only [span t]
  lcash only [pos,small,h]

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
