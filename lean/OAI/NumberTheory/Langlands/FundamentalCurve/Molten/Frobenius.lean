module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Inertia
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Theorem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Coeff

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open ArithmeticIntersections _root_.MeasureTheory Multiplicative

variable {B : Base} {F : GField} {p : Nat.Primes} {e : B.P.Eval p}

theorem inertia_of_pitch [Arith.Ambient B.R] (th : Theorem)
    (pulse : Pulse (tangent (B.artin F) p e) p)
    (match₁ : ∀ g, g ∈ slice (tangent (B.artin F) p e) p 1 ↔
      Price.Matched (B.sector p e F) 1 1 g) :
    Inertia B F p e := by
  let v := B.sector p e F
  let f := v.arFrob ℚ
  obtain ⟨D,h⟩ := pulse.group
  have one (g) : (ofAdd (logPrime p), g) ∈ D ↔ g * f⁻¹ ∈ v.inertia ℚ := by
    simpa [Price.Matched, h, slice] using match₁ g
  have pitch : (ofAdd (logPrime p), f) ∈ D := (one _).mpr (by simp)
  have zero (k) : (1,k) ∈ D ↔ k ∈ v.inertia ℚ := by
    rw [← D.mul_mem_cancel_right pitch]
    simpa using one (k * f)
  refine ⟨pulse, ?_, ?_⟩
  · intro j g
    rw [h]
    have power : ((ofAdd (logPrime p),f) ^ j) = (ofAdd (j * logPrime p), f ^ j) :=
      Prod.ext (by simp [← zsmul_eq_mul]) rfl
    change (_, _) ∈ D ↔ _
    rw [← D.mul_mem_cancel_left (D.inv_mem (D.zpow_mem pitch j)), power]
    simpa using zero ((f ^ j)⁻¹ * g)
  · intro L t l phase full hp A w a b hab s
    obtain ⟨-, cosets,det⟩ := th.cosets phase full p hp e
    rw [h] at cosets det
    have hs : MeasurableSet s := Set.Finite.measurableSet (Set.toFinite _)
    constructor
    · intro split
      obtain ⟨r,-,ae,inv⟩ := det A w hab hs split
      have eq : s = r := by
        funext x
        have := Measure.dense_of_ae ae x
        rwa [(Set.toFinite _).isClosed.closure_eq] at this
      rw [eq]
      exact fun k hk => inv k ((zero k).mpr hk)
    · exact fun i => cosets.split A w a b hab.le hs (fun k hk => i k ((zero k).mp hk))

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
