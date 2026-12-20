module

public import OAI.NumberTheory.ShaAV.SF.Base
public import OAI.NumberTheory.ShaFiniteness.Flags.Reg

/-!
# Payload layout for activation/detection

Adapted from `ShaFiniteness.Layout`, replacing the group of size D²
with the group of size D^(2 dim) and using the new parameter type.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

/-- Output register and independent marker register. -/
structure LayoutV (u : ParamV) (M : Type) where
  y : Reg u.Γ
  mark : Reg M
  disj : Disjoint y.bits mark.bits

namespace LayoutV

variable {u : ParamV} {M : Type} (l : LayoutV u M)

def bits : Finset ℕ := l.y.bits ∪ l.mark.bits

/-- Sends `y` to `y - f(mark)`; on readings this substitutes `y + f(mark)`. -/
def shift (f : M → u.Γ) : Gate :=
  (l.y.prod l.mark l.disj).gate {
    toFun := fun p => (p.1 - f p.2, p.2)
    invFun := fun p => (p.1 + f p.2, p.2)
    left_inv := fun _ => by simp
    right_inv := fun _ => by simp
  }

def perm : Equiv.Perm u.Γ →* Gate := l.y.gate

theorem shift_on (f : M → u.Γ) : (l.shift f).On l.bits :=
  Reg.gate_on (l.y.prod l.mark l.disj) _

theorem shift_eq (f : M → u.Γ) (w : TapeBits) :
    l.shift f w = l.y.put w (l.y w - f (l.mark w)) := by
  rw [shift, Reg.gate_eq, Reg.prod_put, Reg.prod_apply]
  simp

theorem shift_out (f : M → u.Γ) (w : TapeBits) {i : ℕ} (hi : i ∉ l.y.bits) :
    l.shift f w i = w i := by rw [shift_eq, Reg.put_out _ _ _ hi]

@[simp] theorem y_shift (f : M → u.Γ) (w : TapeBits) :
    l.y (l.shift f w) = l.y w - f (l.mark w) := by rw [shift_eq, Reg.put_apply]

@[simp] theorem mark_shift (f : M → u.Γ) (w : TapeBits) :
    l.mark (l.shift f w) = l.mark w := by rw [shift_eq, Reg.put_disjoint _ l.disj.symm]

@[simp] theorem shift_zero : l.shift 0 = 1 :=
  Gate.ext fun _ => by simp [shift_eq]

theorem shift_add (f g : M → u.Γ) : l.shift (f + g) = l.shift f * l.shift g :=
  Gate.ext fun w => by
    rw [Gate.mul_apply, shift_eq, shift_eq, y_shift, mark_shift, shift_eq, Reg.put_put,
        sub_sub, Pi.add_apply, add_comm]

theorem shift_neg (f : M → u.Γ) : l.shift (-f) = (l.shift f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shift_add, neg_add_cancel, shift_zero])

@[simp] theorem y_inv_shift (f : M → u.Γ) (w : TapeBits) :
    l.y ((l.shift f)⁻¹ w) = l.y w + f (l.mark w) := by
  rw [← shift_neg, y_shift, Pi.neg_apply, sub_neg_eq_add]

@[simp] theorem mark_inv_shift (f : M → u.Γ) (w : TapeBits) :
    l.mark ((l.shift f)⁻¹ w) = l.mark w := by rw [← shift_neg, mark_shift]

theorem perm_on (g : Equiv.Perm u.Γ) : (l.perm g).On l.y.bits := l.y.gate_on g

@[simp] theorem y_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.y (l.perm g w) = g (l.y w) := Reg.gate_apply ..

@[simp] theorem mark_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.mark (l.perm g w) = l.mark w := l.mark.put_disjoint l.disj.symm _ _

@[simp] theorem y_inv_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.y ((l.perm g)⁻¹ w) = g⁻¹ (l.y w) := Reg.gate_inv_apply ..

@[simp] theorem mark_inv_perm (g : Equiv.Perm u.Γ) (w : TapeBits) :
    l.mark ((l.perm g)⁻¹ w) = l.mark w := l.mark.put_disjoint l.disj.symm _ _

theorem perm_mul_shift (e : u.Γ ≃+ u.Γ) (f : M → u.Γ) :
    l.perm e.toEquiv * l.shift f = l.shift (e ∘ f) * l.perm e.toEquiv :=
  Gate.ext fun w => by
    rw [Gate.mul_apply, Gate.mul_apply]
    apply l.y.eq_of_eq_and_out
    · rw [y_perm, y_shift, y_shift, y_perm, mark_perm]
      exact map_sub e _ _
    · intro i hi
      rw [(l.perm_on _).out _ hi, l.shift_out _ _ hi, l.shift_out _ _ hi, (l.perm_on _).out _ hi]

end LayoutV
end OAI.NumberTheory.ShaFiniteness
