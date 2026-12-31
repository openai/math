module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PatternLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance

/-!
Restriction pattern bookkeeping to go with the module formulas (compatibility
clauses). Use in the transverse case, where there is a unique output pattern;
the parallel/avoidance conditions in the pose changes plainly correspond.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Restriction

open TimeGroup

variable {G : Ground} {x y : G.Z} {a b : Pattern G.Z} {c d : Pattern G.Pt}

theorem mono (h : G.Restriction x y a c) (k : G.Restriction x y b d)
    (l : a ≤ b) : c ≤ d := by
  rw [Pattern.le_iff, h.carrier, k.carrier]
  constructor
  · rintro _ ⟨g, e, mem⟩
    exact ⟨g, e, l.1 mem⟩
  intro χ
  rw [← ENNReal.ofReal_le_ofReal_iff (d.nonneg _), h.height, k.height, D_eq, D_eq]
  refine duration_mono (fun z => ?_) _
  rw [Pattern.shift_apply, Pattern.shift_apply]
  exact mul_le_mul_of_nonneg_left (l.2 _) (scale_pos x).le

theorem unique (h : G.Restriction x y a c) (k : G.Restriction x y a d) :
    c = d :=
  le_antisymm (h.mono k le_rfl) (k.mono h le_rfl)

theorem add (h : G.Restriction x y a c) (k : G.Restriction x y b d) :
    G.Restriction x y (a+b) (c+d) where
  carrier := by
    rw [Pattern.carrier_add, Pattern.carrier_add, h.carrier, k.carrier]
    ext
    simp [incidence, and_or_left, exists_or]
  height χ := by
    rw [Pattern.add_apply, ENNReal.ofReal_add (c.nonneg _) (d.nonneg _), h.height, k.height, D_add]

theorem shift {u v} (h : G.Restriction (u*x) (v*y) a c) :
    G.Restriction x y (a.shift u v) c where
  carrier := by
    ext
    rw [h.carrier]
    simp [incidence, div_eq_mul_inv, mul_assoc]
  height _ := by rw [h.height, D_shift]

variable [G.LambdaRules]

theorem flip (h : G.Restriction x y a c) :
    G.Restriction y x a.flip c where
  carrier := by
    rw [h.carrier]
    ext χ
    constructor
    · rintro ⟨g, e, l⟩
      refine ⟨g⁻¹, inv_smul_eq_iff.mpr e.symm, ?_⟩
      simpa [div_eq_mul_inv, mul_assoc] using l
    · rintro ⟨g, e, l⟩
      refine ⟨g⁻¹, inv_smul_eq_iff.mpr e.symm, ?_⟩
      simpa [div_eq_mul_inv, mul_assoc] using l
  height _ := by rw [h.height, D_flip]

theorem right [ContinuousConstSMul G.Z G.Pt] (h : G.Restriction x y a c) (z) :
    G.Restriction (x*z) (y*z) a (c.turn z) where
  carrier := by
    ext χ
    rw [Pattern.mem_carrier_turn, h.carrier]
    constructor
    · rintro ⟨g, e, l⟩
      refine ⟨z⁻¹ * (g*z), by simp [mul_smul, e], ?_⟩
      simpa [div_eq_mul_inv, mul_assoc] using l
    · rintro ⟨g, e, l⟩
      refine ⟨z * (g*z⁻¹), by simp [mul_smul, e], ?_⟩
      simpa [div_eq_mul_inv, mul_assoc] using l
  height _ := by
    rw [Pattern.turn_apply, ENNReal.ofReal_mul (scale_pos _).le, h.height, D_right]
