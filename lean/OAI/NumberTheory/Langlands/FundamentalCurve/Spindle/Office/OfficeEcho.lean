module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office

/-!
# Similarity of raw price profiles
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped ENNReal
open MeasureTheory

namespace Office
variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
variable [Lattice M] [BoundedOrder M] [Ranked M]

def fuel' (p : Office L) := fuel p.reg p.d

structure Multiple (p : Office L) (q : Office M) (a : ℝ) : Prop where
  size : rk (⊤ : L) = rk (⊤ : M) * a
  total : p.d ⊤ = q.d ⊤ * a
  call' (t) : p.call [] t = q.call [] t * a

variable {p : Office L} {q : Office M} {a : ℝ}

namespace Multiple

lemma shift (h : p.Multiple q a) (b) : (p.shift b).Multiple (q.shift b) a where
  size := h.size
  total := by simp only [Office.shift, h.total, h.size]; ring
  call' t := by rw [call_shift, call_shift, h.call']

lemma kernel (h : p.Multiple q a) (t) :
    fuelKernel p.reg p.d t = fuelKernel q.reg q.d t * a := by
  rw [fuelKernel, ← call_nil, h.call', call_nil, fuelKernel, h.size, h.total]
  split <;> ring

lemma fuel (h : p.Multiple q a) (ha : 0 ≤ a) :
    p.fuel' = q.fuel' * ENNReal.ofReal a := by
  simp only [fuel', Langlands.fuel, h.kernel, ENNReal.ofReal_mul' ha]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_assoc]

end Multiple

omit [BoundedOrder L] [BoundedOrder M] in
lemma Link.simpleCall {f} (h : p.Link q f) (t) : q.call [] t = p.call [] t :=
  h.call [] t

lemma Link.fuel {f} (h : p.Link q f) (ht : p.reg ⊤) : q.fuel' = p.fuel' := by
  have ft : f ⊤ = ⊤ := map_top h.iso
  have m : q.Multiple p 1 :=
    ⟨by rw [← ft,h.rk',mul_one], by rw [← ft,h.fee _ ht,mul_one],
      fun t => by rw [mul_one,h.simpleCall]⟩
  simpa using m.fuel zero_le_one

end Office

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
