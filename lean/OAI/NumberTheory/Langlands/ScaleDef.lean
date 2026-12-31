module

public import OAI.NumberTheory.Langlands.PriceDefs

/-!
# Scale and rotate a price
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace Cuts

variable {C : TriCat.{0}} (P : Cuts C)

/-- Add `α` to all phases. -/
def shift (α : ℝ) : Cuts C where
  High p := P.High (p - α)
  Low p := P.Low (p - α)
  high_iso := P.high_iso
  low_iso := P.low_iso
  high_susp {X Y p} h := by simpa [add_sub_right_comm p 1] using P.high_susp (p := p-α) h
  low_susp {X Y p} h := by simpa [add_sub_right_comm p 1] using P.low_susp (p := p-α) h
  orth := P.orth
  high_mono h le := P.high_mono h (by linarith)
  low_mono h le := P.low_mono h (by linarith)
  exists_cut p := P.exists_cut (p - α)
  bounded X := by
    obtain ⟨a, b, h⟩ := P.bounded X
    exact ⟨a + α, b + α, by simpa⟩

end Cuts

namespace Price

noncomputable section

variable {C : TriCat.{0}} (P : Price C)

def scalePos (k α : ℝ) (hk : 0 < k) : Price C where
  toCuts := P.toCuts.shift α
  Z X := k * ray α * P.Z X
  add h := by rw [P.add h, mul_add]
  sector {a b X} hab hw h l nz := by
    obtain ⟨p, ⟨hp, hp'⟩, hZ, eq⟩ := P.sector (a := a-α) (b := b-α)
      (by linarith) (by linarith) h l nz
    have n : ‖ray α‖ = 1 := by simp [ray, Complex.norm_exp, Complex.mul_re]
    refine ⟨p + α, ⟨by linarith, by linarith⟩, ?_⟩
    rw [norm_mul, norm_mul, n, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, mul_one]
    refine ⟨mul_pos hk hZ, ?_⟩
    have add : ray (p + α) = ray p * ray α := by
      simp [ray, mul_add, add_mul, Complex.exp_add]
    nth_rw 1 [eq]
    rw [add, Complex.ofReal_mul]
    ring

/-- Multiply the charge by `k * ray α` (`k` must be positive; defaults to one),
adding `α` to all phases. -/
def scale (k α : ℝ) : Price C :=
  P.scalePos (if 0 < k then k else 1) α (by split <;> [assumption; norm_num])

variable {k : ℝ}

lemma scale_high (k α p : ℝ) (X : C) :
    (P.scale k α).High p X ↔ P.High (p - α) X := .rfl

lemma scale_low (k α p : ℝ) (X : C) :
    (P.scale k α).Low p X ↔ P.Low (p - α) X := .rfl

lemma scale_Z (hk : 0 < k) (α : ℝ) (X : C) :
    (P.scale k α).Z X = k * ray α * P.Z X := by
  change ((if 0 < k then k else 1 : ℝ) : ℂ) * _ * _ = _
  rw [ite_eq_left hk]

end
end Price
end OAI.NumberTheory.Langlands
