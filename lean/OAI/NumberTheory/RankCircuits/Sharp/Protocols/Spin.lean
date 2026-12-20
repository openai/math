module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Recode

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

/-- Field overheads absorbed when working over a single fixed field. -/
def lint (K : Type) [Field K] [NumberField K] := 2 * (dimℚ K + rdLog K + HR.rad K)

@[scoped cash_rule rhs]
theorem lint_bound (K : Type) [Field K] [NumberField K] :
    2 ≤ lint K ∧ 2 * dimℚ K ≤ lint K ∧
    2 * rdLog K ≤ lint K ∧ 2 * HR.rad K ≤ lint K := by
  unfold lint; exact ⟨by cash only,by cash only,by cash only,by cash only⟩

namespace Payload

variable {C D : ℝ} (pc : 1 ≤ C)
    (pd : C + 8 * lint K + C * lint K ^ 6 ≤ D)
include pc pd

theorem absorb {m : ℕ} (pos : 0 < m)
    {ℓ : ℝ} (l : 0 < ℓ) (r : ℓ ≤ 1) (w : ℝ) {g : ℝ} :
    load K C ℓ m (w+lint K) (lint K * g) ≤
    w + m * (D * log (2/ℓ)) + D * g^6 / ℓ := by
  have val : C * lint K^6 ≤ D := by cash only [pd,pc]
  rw [load,mul_pow,←mul_assoc C]

  refine add_le_add ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right val
    (by positivity)) l.le)
  have step : C + 8*lint K ≤ D := by lcash only [pd,pc]
  have rebate : discFactor m * (rdLog K/2) + C * log (2/ℓ) + lint K ≤ D * log (2/ℓ) := by
    have a : 1/2 ≤ log (2/ℓ) := by lcash only [l,r]
    cash only [a,step]
  cash only [rebate,show (1:ℝ) ≤ m by exact_mod_cast pos]

theorem packets [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
    {ι : K →+* F} (root : Payload P ι C) (full : ∀ j : F →+* F, Payload P j C) :
    Packets P D := by
  have le : C ≤ D := by lcash only [pc,pd]
  constructor
  · intro j b r m pos w wide B ne small g h
    obtain ⟨x,t,u,e,c⟩ := full j b r m pos w wide B ne small g h
    have price : load F C b.ell m w g ≤ load F D b.ell m w g :=
      le_trans (le_add_of_nonneg_right (sub_nonneg.mpr le))
        (load_slack le b.ell_pos (ell_one b r) h)
    exact ⟨x,t,u,e,c.trans (mul_le_mul_of_nonneg_left price (by lcash only))⟩
  intro b r m pos I _ v w nonneg B ne small g h
  obtain ⟨x,t,u,e,c⟩ := root b r m pos (w + lint K) (by lcash only [nonneg])
    (digits K B) ne.map (dig_small K (fun z hz => (small z hz).trans (by lcash only)))
    (lint K*g) (by lcash only [h])
  obtain ⟨y,tag,use,ey,cy⟩ := recode t u v
  refine ⟨y,tag,use,?_,?_⟩
  · rw [ey]
    rw [digits,Finset.card_map] at e
    apply mul_le_mul_of_nonneg_left (le_trans _ e) (by positivity)
    exact sub_le_sub le_rfl (by lcash only [h])
  · rw [mul_assoc]
    exact cy.trans (mul_le_mul_of_nonneg_left
      (c.trans (mul_le_mul_of_nonneg_left (absorb pc pd pos b.ell_pos (ell_one b r) _)
        (by lcash only))) (by positivity))

end Payload
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
