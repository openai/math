/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Manifest

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

structure Gauge where
  /-- 0 canonical, 1 separated, 2 separated ratio -/
  shape : Fin 3
  /-- p-exponent. Positive shrinks. -/
  shift : ℤ

/-- Local lattice mode: shape and twist. -/
abbrev Mode := Hy Gauge

namespace Mode
@[internal] def shape (m : Mode) : Hy (Fin 3) := ★(m.shape)
@[internal] def shift (m : Mode) : ℤˢ := ★(m.shift)

@[internal] def twist (m : Mode) (e : ℤˢ) : Mode := ★(⟨m.shape, m.shift + e⟩)
@[internal] def canon : Mode := std ⟨0,0⟩
@[internal] def sep : Mode := std ⟨1,0⟩
@[internal] def ratio : Mode := std ⟨2,0⟩

@[internal] def IsSep (m : Mode) := sep.shape ≤ m.shape
@[internal] def IsRatio (m : Mode) := m.shape = ratio.shape

variable (m : Mode)

@[simp] theorem shape_twist (e) : (m.twist e).shape = m.shape := by standardize; rfl
@[simp] theorem shift_twist (e) : (m.twist e).shift = m.shift + e := by standardize; rfl

@[simp] theorem shift_canon : canon.shift = 0 := by standardize; rfl
@[simp] theorem shift_sep : sep.shift = 0 := by standardize; rfl
@[simp] theorem shift_ratio : ratio.shift = 0 := by standardize; rfl

theorem shape_min : canon.shape ≤ m.shape := by standardize; exact Fin.zero_le _
theorem shape_max : m.shape ≤ ratio.shape := by standardize; exact Fin.le_last _

theorem ext {m n : Mode} (h : m.shape = n.shape) (e : m.shift = n.shift) : m = n := by
  standardize with h e; cases m; cases n; simp_all

@[simp] theorem twist_zero : m.twist 0 = m := by apply Mode.ext <;> simp

theorem twist_add (e e') : m.twist (e+e') = (m.twist e).twist e' := by
  apply Mode.ext <;> simp [add_assoc]

theorem by_cases {P : Mode → Prop}
    (hc : ∀ e, P (canon.twist e)) (hs : ∀ e, P (sep.twist e))
    (hr : ∀ e, P (ratio.twist e)) (m) : P m := by
  have h : m = canon.twist m.shift ∨ m = sep.twist m.shift ∨ m = ratio.twist m.shift := by
    standardize
    obtain ⟨i,s⟩ := m
    fin_cases i <;> simp
  rcases h with h|h|h
  · exact h.symm ▸ hc _
  · exact h.symm ▸ hs _
  · exact h.symm ▸ hr _

end Mode

namespace Params
variable (z : Params)

/-- Normalized exponent. -/
@[internal,trop_unfold] def load (e : ℤˢ) : ℝˢ := e / (z.n : ℝˢ)

/-- Moderate normalized twist. -/
@[trop_unfold] def Valid (m : Mode) := z.d.Mod (z.load m.shift)

@[simp] theorem load_zero : z.load 0 = 0 := by standardize; simp
theorem load_add (e e') : z.load (e+e') = z.load e + z.load e' := by standardize; simp [add_div]

theorem fare_eq (p : HPrime) (e : ℤˢ) : z.fare p e = z.load e * p.log := by
  unfold fare load
  ring

@[trop_trigger hintCast] theorem cast_shift_twist (m : Mode) (e : ℤˢ) :
    ((m.twist e).shift : ℝˢ) = (m.shift : ℝˢ) + (e : ℝˢ) := by simp [hintCast_add]
@[trop_trigger hintCast] theorem cast_shift_canon : (Mode.canon.shift : ℝˢ) = 0 := by simp
@[trop_trigger hintCast] theorem cast_shift_sep : (Mode.sep.shift : ℝˢ) = 0 := by simp
@[trop_trigger hintCast] theorem cast_shift_ratio : (Mode.ratio.shift : ℝˢ) = 0 := by simp

theorem valid_canon : z.Valid .canon := by trop
theorem valid_sep : z.Valid .sep := by trop
theorem valid_ratio : z.Valid .ratio := by trop

theorem Valid.twist {z} {m : Mode} {e} (hm : Valid z m) (he : z.d.Mod (z.load e)) :
    z.Valid (m.twist e) := by trop

end Params
end OAI.NumberTheory.RankCircuits.Square
