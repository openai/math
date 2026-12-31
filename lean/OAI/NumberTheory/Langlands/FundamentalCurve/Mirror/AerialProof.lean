module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic.Sky
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.ZeroPath

/-! Descent along a common denominator clearing. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable [Phases] [Division] [TorsionData] [PhaseLaws] [UnaryLaws]

namespace Mosaic.Isotope

variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] {X : C}
variable {L : Type} [AddCommGroup L] {a : Mosaic L X} (h : a.Isotope)

include h

lemma air (x) : (a.ribbon x).Air where
  toLaw := a.law x
  mass hd _ := (a.mass (fun i => by rw [h,add_zero]; exact hd) _).trans
    (by rw [h.total,add_zero])

variable [TorsionLaws] {n : ℤ} [NeZero n] {R : L → Ribbon X}
variable (hr : ∀ x, (a.ribbon x).Rollback (R x) n)

include hr

lemma openSky (x) : (R x).OpenSky where
  toLaw := (@hr x).law (a.law x)
  mass {d} hd u := by
    apply mul_left_cancel₀ (show (n:ℝ)^2 ≠ 0 by exact_mod_cast pow_ne_zero _ (NeZero.ne n))
    rw [← (@hr x).mass (a.law x) hd.ne', (h.air x).mass
      (mul_pos (sq_pos_of_ne_zero (NeZero.ne n)) hd)]
    push_cast; ring
  covers m := by
    obtain ⟨k,hk⟩ : ∃ k, max m 0 < n*k := by
      refine ⟨n*(max m 0 + 1),?_⟩
      rw [← mul_assoc,← sq]
      exact lt_of_lt_of_le (by omega : _ < max m 0 + 1) (le_mul_of_one_le_left (by omega)
        (by have := sq_pos_of_ne_zero (NeZero.ne n); omega))
    refine ⟨_,hk,_,fun {d u f} hf => ?_,h.air (k • x)⟩
    convert a.scale ((hr x).mp hf).1 k using 2
    · rw [mul_comm n k, mul_pow,mul_assoc,Int.cast_mul, mul_assoc]; rfl
    · rw [Int.cast_mul,mul_assoc]

lemma aerial [LengthComplete C] [Random.API] [SurfaceLaws] : Aerial R where
  air := h.openSky hr
  semi x A := by
    have hc := (@hr x).covered
    have deg := hc.degree (h.openSky hr x).toAir.full (by rw [mul_zero]; exact (h.air x).full) A
    by_contra! e
    have hp : 0 < a.degree x A :=
      deg.trans_gt (EReal.mul_pos (by exact_mod_cast sq_pos_of_ne_zero (NeZero.ne n)) e)
    have hu := a.upper x 0 A (fun i hi => by
      change 0 < (a.tile i).q _ at hi
      rw [h] at hi; exact (lt_irrefl _ hi).elim)
    simpa using hp.trans_le hu
  scalar hf y := (hr _).mpr
    ⟨a.zero_scalar (code_scale hf n) y,fun s l hl => by
      dsimp only; rw [(mem_code.mp hf).1 _ _ hl,mul_smul]⟩
  neg {x d u f} hf := by
    obtain ⟨hf,he⟩ := (hr x).mp hf
    refine (hr _).mpr ⟨?_,fun s l hl => ?_⟩
    · simpa [Mosaic.ribbon] using a.scale hf (-1)
    · dsimp only
      rw [neg_add,he _ hl.neg,multiplier,multiplier,delta_neg hl,
        phase_neg_left,←phase_neg_right,neg_add,mul_neg,neg_neg]
  sky x _ hd u := h.sky hr x hd u

end Mosaic.Isotope


theorem aerialLaw [SurfaceLaws] [Random.API] [TorsionLaws] : AerialLaw where
  descend := by
    intro L _ C _ _ _ _ X a h n _
    choose R hr using fun x => (a.law x).rollback n
    exact ⟨R,hr,h.aerial hr⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
