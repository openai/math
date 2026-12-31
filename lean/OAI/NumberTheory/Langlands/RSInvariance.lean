module

public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
public import OAI.NumberTheory.Langlands.RS.Integral
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas

/-! Invariance of the integrands on GL under left unipotent action. -/

public section

namespace OAI.NumberTheory.Langlands

open MGL

variable {R : Type} [CommRing R] [TopologicalSpace R] {m n : ℕ}
  {ψ : AddCharacter R}

theorem AddCharacter.IsWhittaker.precomp_embedUL
    {W : MGL n R → ℂ} (hw : ψ.IsWhittaker W) (h : m ≤ n) :
    ψ.IsWhittaker (fun g => W (embedUL h g)) := by
  intro u g
  dsimp only
  rw [map_mul, hw.eq ((embedUL_mem_unip ..).2 u.property), simpleSum_embedUL]
  rfl

namespace RS

variable [UnitVol R]

private theorem nu_mul (s : ℂ) (u : unip m R) (g : MGL m R) :
    nu s (u.val * g) = nu s g := by
  have h : detNorm u.val = 1 := by
    change uvol (det u.val) = 1
    rw [det_of_mem_unip u.property, map_one]
  rw [map_mul, nu_apply, h, Complex.ofReal_one, Complex.one_cpow, one_mul]

variable {W' : MGL m R → ℂ}

theorem ieqFn_invariant {W : MGL m R → ℂ}
    (hw : ψ.IsWhittaker W) (hw' : ψ⁻¹.IsWhittaker W')
    (Φ : (Fin m → R) → ℂ) (s : ℂ) (u : unip m R) (g : MGL m R) :
    ieqFn W W' Φ s (u.val * g) = ieqFn W W' Φ s g := by
  rw [ieqFn, ieqFn, nu_mul, lastRow_mul_of_mem_unip u.property,
    hw.mul_inv hw']

theorem iadjFn_invariant {W : MGL (m+1) R → ℂ}
    (hw : ψ.IsWhittaker W) (hw' : ψ⁻¹.IsWhittaker W')
    (s : ℂ) (u : unip m R) (g : MGL m R) :
    iadjFn W W' s (u.val * g) = iadjFn W W' s g := by
  rw [iadjFn, iadjFn, nu_mul]
  exact congrArg (· * _) ((hw.precomp_embedUL _).mul_inv hw' u g)

theorem bFn_invariant (b : Balanced) {W : MGL (b.rank m) R → ℂ}
    (hw : ψ.IsWhittaker W) (hw' : ψ⁻¹.IsWhittaker W')
    (Φ : (Fin m → R) → ℂ) (s : ℂ) (u : unip m R) (g : MGL m R) :
    bFn b W W' Φ s (u.val * g) = bFn b W W' Φ s g := by
  cases b
  · exact ieqFn_invariant hw hw' _ _ u g
  · exact iadjFn_invariant hw hw' _ u g

end RS
end OAI.NumberTheory.Langlands
