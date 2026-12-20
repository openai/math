module

public import OAI.NumberTheory.RankCircuits.XL.Reef.Transport
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import OAI.NumberTheory.RankCircuits.XL.EC.Wind

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] {E D : WeierstrassCurve F}

scoped instance [E.IsShortNF] (f : F →+* K) : (E.map f).IsShortNF :=
  ⟨by simp, by simp, by simp⟩

scoped instance [E.IsCharNeTwoNF] (f : F →+* K) : (E.map f).IsCharNeTwoNF :=
  ⟨by simp, by simp⟩

theorem short_ext [E.IsShortNF] [D.IsShortNF] (ha : E.a₄ = D.a₄) (hb : E.a₆ = D.a₆) :
    E = D := by
  ext <;> simp [ha, hb]

def short (a b : F) : WeierstrassCurve F := ⟨0,0,0,a,b⟩

instance (a b : F) : (short a b).IsShortNF := ⟨rfl,rfl,rfl⟩

@[simp] theorem short_a (a b : F) : (short a b).a₄ = a := rfl
@[simp] theorem short_b (a b : F) : (short a b).a₆ = b := rfl

theorem edisc (E : WeierstrassCurve F) [E.IsElliptic] : E.Δ ≠ 0 :=
  E.Δ'.ne_zero

theorem short_nd (E : WeierstrassCurve F) [E.IsShortNF] [E.IsElliptic] :
    4 * E.a₄ ^ 3 + 27 * E.a₆ ^ 2 ≠ 0 :=
  right_ne_zero_of_mul (E.Δ_of_isShortNF ▸ edisc E)

theorem jmul (E : WeierstrassCurve F) [E.IsElliptic] : E.j * E.Δ = E.c₄ ^ 3 := by
  rw [j, Units.val_inv_eq_inv_val, coe_Δ']
  field_simp [edisc E]

theorem short_j (E : WeierstrassCurve F) [E.IsShortNF] [E.IsElliptic] :
    E.j * (4 * E.a₄ ^ 3 + 27 * E.a₆ ^ 2) = 6912 * E.a₄ ^ 3 :=
  (eq_div_iff (short_nd E)).mp E.j_of_isShortNF

theorem short_ja [CharZero F] [E.IsShortNF] [E.IsElliptic] :
    E.j = 0 ↔ E.a₄ = 0 := by
  constructor <;> intro h <;> kron_ideal [short_nd E, short_j E, h]

theorem short_jb [CharZero F] [E.IsShortNF] [E.IsElliptic] :
    E.j = 1728 ↔ E.a₆ = 0 := by
  constructor <;> intro h <;> kron_ideal [short_nd E, short_j E, h]

theorem short_ell [CharZero F] (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (short a b).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [Δ_of_isShortNF]
    exact mul_ne_zero (by norm_num) h)⟩

theorem short_eq [E.IsShortNF] : E = short E.a₄ E.a₆ :=
  short_ext rfl rfl

variable [E.IsShortNF] [D.IsShortNF]

theorem seqn {P : Pt E} (hp : P ≠ 0) :
    P.y ^ 2 = P.x ^ 3 + E.a₄ * P.x + E.a₆ := by simpa using Pt.eqn hp

theorem sneg (P : Pt E) : (-P).y = -P.y := by
  by_cases hp : P = 0
  · simp [hp]
  rw [Pt.y_neg hp]; simp

variable [E.IsElliptic]

/-- Scaling. -/
def scale (u : F) (ne : u ≠ 0)
    (ha : D.a₄ = u ^ 4 * E.a₄) (hb : D.a₆ = u ^ 6 * E.a₆) :
    Pt E ≃+ Pt D :=
  Pt.change ⟨(Units.mk0 u ne)⁻¹,0,0,0⟩ (by
    ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆, ha, hb])

theorem x_scale (u : F) (ne : u ≠ 0)
    (ha : D.a₄ = u ^ 4 * E.a₄) (hb : D.a₆ = u ^ 6 * E.a₆)
    (P : Pt E) : (scale u ne ha hb P).x = u ^ 2 * P.x := by
  by_cases hp : P = 0
  · simp [hp]
  rw [scale, Pt.x_change _ _ hp]
  simp [mul_comm]

theorem y_scale (u : F) (ne : u ≠ 0)
    (ha : D.a₄ = u ^ 4 * E.a₄) (hb : D.a₆ = u ^ 6 * E.a₆)
    (P : Pt E) : (scale u ne ha hb P).y = u ^ 3 * P.y := by
  by_cases hp : P = 0
  · simp [hp]
  rw [scale, Pt.y_change _ _ hp]
  simp [mul_comm]
