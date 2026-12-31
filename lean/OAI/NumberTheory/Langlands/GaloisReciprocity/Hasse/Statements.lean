module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System.Claims

/-!
# The alternating-product statement and product manipulation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


variable {F E : Type} [Field F] [NumberField F] [Field E]
  [Cohomology] [FiniteDimensionality]
  [PeriodRings] [LocalWDData]

namespace System

variable (L : System F E) (σ : E →+* ℂ) (d : ℕ)
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

def zeta : MerUnits :=
  ∏ m ∈ Finset.range (2*d+1), L.completion σ m ι ^ ((-1 : ℤ) ^ m)

/-- Functional equation for Z, using the individual root numbers. -/
def ZetaFE : Prop :=
  ∀ ε : ℕ → ℂˣ, (∀ m ≤ 2*d, ‖(ε m : ℂ)‖ = 1 ∧
    L.completion σ m ι = MerUnits.const (ε m) * (L.dual.completion σ m ι).reflect (m+1)) →
    let c := ∏ m ∈ Finset.range (2*d+1), ε m ^ ((-1 : ℤ) ^ m)
    ‖(c : ℂ)‖ = 1 ∧
    L.zeta σ d ι = MerUnits.const c * (L.dual.zeta σ d ι).reflect (d+1)

end System

/-- P8 `cor:hasse-zeta` conclusion, together with some supporting facts. -/
structure CoeffSystem.ZetaClaim (L : CoeffSystem F E) (σ : E →+* ℂ) (d : ℕ)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) : Prop where
  fe : L.system.ZetaFE σ d ι
  good {v} (M : L.GoodModel σ v) :
    M.Zeta (localZeta d (fun m => L.system.poly σ m ι v))
  unramified (m) {v} (M : L.GoodModel σ v) (away : v.p.val ≠ p) :
    (L.system.rep σ m ι).UnramifiedAt v
  cofinite : ∀ᶠ v in Filter.cofinite, Nonempty (L.GoodModel σ v)

namespace System

variable {L : System F E} {σ : E →+* ℂ} {d : ℕ}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}

theorem zetaFE_of
    (pair : ∀ i j : ℕ, i+j=2*d →
      (L.dual.completion σ i ι).reflect (i+1) =
      (L.dual.completion σ j ι).reflect (d+1)) :
    L.ZetaFE σ d ι := by
  intro ε he
  constructor
  · change ‖Units.coeHom _ (∏ i ∈ Finset.range (2*d+1), ε i ^ ((-1 : ℤ)^i))‖ = _
    rw [map_prod, norm_prod]
    apply Finset.prod_eq_one
    intro i hi
    simp [norm_zpow, (he i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1]
  · rw [zeta, zeta, ← Finset.prod_range_reflect (fun j => L.dual.completion σ j ι ^ _)]

    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have e : (-1 : ℤ)^(2*d+1-1-i) = (-1)^i := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two i,
        show (2*d+1-1-i)%2 = i%2 from by omega]
    rw [(he i hi').2, map_zpow, map_zpow, e, mul_zpow,
      pair i (2*d+1-1-i) (by omega)]

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
