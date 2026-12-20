module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Padded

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

namespace Plan

variable (p : Plan K)

/-- Recoverable margin at each noise sensor. -/
structure Margin (P : Setup F S) (ι : K →+* F) (extra : ℝ) where
  r : p.I → ℝ
  cost : ∑ i, (p.refCost i - r i) ≤ p.eps + extra
  earn (i) (x : Batch P K) :
    Sealed ι (p.band i) 1 (p.wall i) x → p.u * x.e ≤ p.limit i →
      r i ≤ p.h * x.excess (p.band i) 1 + p.eps * (p.limit i - p.u * x.e)

/-- Extra fee multiplier, per unit g+log L, in coarse perturbation. -/
def premium (K : Type) [Field K] [NumberField K] (C D : ℝ) :=
  D * C * (rdLog K / 2 + 10)

theorem ref_bound (i) :
    p.refCost i ≤ p.C * (rdLog K / 2 + 10) / p.t.L := by
  rw [refCost,h,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total ((p.band i).target K) 0 with n|n
  · exact (mul_nonpos_of_nonneg_of_nonpos (by lcash only) n).trans (by lcash only)
  · have b : p.t.a ≤ p.C * (p.band i).a := by lcash only [p.good.lower i]
    apply (mul_le_mul_of_nonneg_right b n).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (coarse_target _ (p.good.ratio i)) (by lcash only)

variable {p} {ι : K →+* F} {extra : ℝ} [IsGalois ℚ K]

/-- Coarse: margin zero via harvest. -/
theorem coarse [Laws P] [Harvest P] (hard : p.soft = false)
    (fee : premium K p.C p.D * (p.g + log p.t.L) ≤ extra) :
    Nonempty (p.Margin P ι extra) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · apply le_trans _ (fee.trans (le_add_of_nonneg_left p.eps_pos.1.le))
    simp_rw [sub_zero]
    apply (Finset.sum_le_sum fun i _ => p.ref_bound i).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,premium]
    apply (mul_le_mul_of_nonneg_right (p.good.hard hard) (by lcash only)).trans
    have L : 0 < (p.t.L:ℝ) := by lcash only
    apply le_of_eq
    field_simp
  · intro i x s e
    exact add_nonneg (mul_nonneg (by lcash only) s.harvest)
      (mul_nonneg (by lcash only) (sub_nonneg.mpr e))

def spread (p : Plan K) := p.θ + p.eps

theorem Margin.withdraw [Spectrum.WAPI] [Fintype N] [Nonempty N]
    (m : p.Margin P ι extra) (i)
    {x : Desk P α} {X : α → N → 𝓞 K}
    (tag : Mark ι (p.band i) 1 x X) (noise : p.Noise i X)
    (e : p.t.eu K N * x.H X ≤ p.limit i)
    (s : Reveal x X) :
    0 ≤ p.t.hu N * s.r - p.price i * (p.t.eu K N * x.H X) - m.r i +
      p.spread * (p.limit i - p.t.eu K N * x.H X) := by
  apply le_of_forall_pos_le_add
  intro δ pos
  obtain ⟨y,f,b,h⟩ := tag.batch noise.2 s (div_pos pos (p.t.hu_pos N))
  have earn := m.earn i y f
  rw [p.price_batch,←p.emul (N := N),b] at earn
  have z := mul_le_mul_of_nonneg_left h (p.t.hu_pos N).le
  rw [p.hmul,mul_add,mul_div_cancel₀ _ (p.t.hu_pos N).ne'] at z
  rw [spread]
  cash only [earn e,e,z]

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
