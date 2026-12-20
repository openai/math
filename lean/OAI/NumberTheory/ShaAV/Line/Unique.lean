module
public import OAI.NumberTheory.ShaAV.Line.Sections
public import OAI.NumberTheory.ShaAV.PV.Const

/-!
# Uniqueness up to constants
-/

public section

namespace SAV.PV.Line

variable {X : PV} {L M : X.Line} {f g : X → ℂ}

theorem eq_of_mem_one (hf : f ∈ (1 : X.Line).Γ) (hX : X.Irred) (x y : X) :
    f x = f y :=
  X.regAt_const hX (fun z => regAt_one.mp (hf z)) x y

theorem eq_of_eval (hf : f ∈ L.Γ) (hg : L.Unit g) (hX : X.Irred)
    {x : X} (he : f x = g x) : f = g := by
  have h := div_mem hf hg.mem hg.ne
  rw [div_self'] at h
  funext y
  have h' : f y / g y = 1 :=
    (eq_of_mem_one h hX y x).trans (by rw [Pi.div_apply, he, div_self (hg.ne x)])
  exact (div_eq_one_iff_eq (hg.ne y)).mp h'

/-- Two nowhere-vanishing sections coincide if equal at a point. -/
theorem Unit.unique (hf : L.Unit f) (hg : M.Unit g) (hX : X.Irred) (h : L = M)
    {x : X} (he : f x = g x) : f = g :=
  eq_of_eval (hf.cast h).mem hg hX he

/-- If a line and its inverse both admit nonzero sections, each such section
is nowhere vanishing. -/
theorem unit_of_inverse (hf : f ∈ L.Γ) (hg : g ∈ (L⁻¹).Γ)
    (hf' : f ≠ 0) (hg' : g ≠ 0) (hX : X.Irred) :
    L.Unit f := by
  refine ⟨hf, ?_⟩
  intro x he
  have h := mul_mem hf hg
  rw [mul_inv_cancel] at h
  apply mul_ne_zero_of_mem hX hf hg hf' hg'
  funext y
  rw [eq_of_mem_one h hX y x, Pi.mul_apply, he, zero_mul, Pi.zero_apply]

end SAV.PV.Line
