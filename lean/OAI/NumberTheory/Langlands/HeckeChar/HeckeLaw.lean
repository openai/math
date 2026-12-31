module

public import OAI.NumberTheory.Langlands.HarmonicLaw
public import OAI.NumberTheory.Langlands.HeckeChar.HeckeComparison

/-!
# Spectral GRH for Hecke L-functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands Langlands

open Langlands.HeckeLFunctions Langlands.GlobalLanglandsGroup Complex Module Langlands.EulerData

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    (H : HilbRep (TimeGroup K))
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (χ : HeckeChar F)

/-- Multiplicity space as eigenspace (left action).
Time at t, trivial χ: fixed by KF, and time acts by `exp (-I*t*x)`. -/
def eigenspace (t : ℝ) : Submodule ℂ H where
  carrier := {x | ∀ z : ZF K ι,
    H.ρ (ZF.subtype K ι z) x = (χ.pic K ι z * timeChar (-t) z.1) • x}
  zero_mem' _ := by simp
  add_mem' hx hy z := by rw [map_add, hx z, hy z, smul_add]
  smul_mem' c _ hx z := by rw [map_smul, hx z, smul_comm]

def m (t : ℝ) : ℕ := finrank ℂ (χ.eigenspace H ι t)

variable (hχ : χ.IsUnitary)

private abbrev V (t : ℝ) := ((H.timeTwist (I*t)).resTime (KF K ι))

private theorem mem_eigenspace (t) (x) :
    x ∈ χ.eigenspace H ι t ↔
      ∀ z, (V H ι t).ρ z x = χ.pic K ι z • x := by
  apply forall_congr'
  intro z
  change _ ↔ timeChar t z.1 • H.ρ (ZF.subtype K ι z) x = _
  rw [← smul_right_inj (timeChar_ne_zero t z.1), smul_smul,
    mul_left_comm, timeChar_mul_neg, mul_one]

theorem intertwining (t) :
    Nonempty (H.twistedFrom (KF K ι) (χ.picX K ι hχ).urep t ≃ₗ[ℂ] χ.eigenspace H ι t) := by
  let X := χ.picX K ι hχ
  have d : X.dim = 1 := UDual.dim_line ..
  let e : X.Space ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq _ _ (by simpa [URep.Space] using d)
  let v := e.symm 1
  have hv : e v = 1 := e.apply_symm_apply _
  have hv' (x : X.Space) : e x • v = x :=
    e.injective <| by rw [map_smul, hv, smul_eq_mul, mul_one]
  have act (z) (x : X.Space) : X.act z x = χ.pic K ι z • x := by
    unfold X picX
    erw [UDual.act_line]
    rfl
  change Nonempty ((V H ι t).From X.urep ≃ₗ[ℂ] _)
  exact ⟨{
    toFun := fun f => ⟨f v, by
      rw [mem_eigenspace]
      intro z
      rw [← HilbRep.From.apply_act f, act, map_smul]⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun y => HilbRep.From.mk (e.toLinearMap.smulRight y.val) (by
      intro z x
      change e (X.act z x) • _ = (V H ι t).ρ z (e x • y.val)
      rw [act, map_smul, smul_assoc, smul_comm, map_smul, (mem_eigenspace ..).mp y.2 z])
    left_inv := by
      intro f
      ext x
      exact (map_smul f _ _).symm.trans (congrArg f (hv' x))
    right_inv := by
      intro x
      ext
      change e v • x.val = _
      rw [hv, one_smul]
  }⟩

/-- P3 Theorem hecke:theorem (including P3 Theorem 1.1).
Divisor uses the centered completion; `ord` also on the variant with the usual Tate
conductor power (constant factor harmless). Signed spectrum has poles at `-I*t, 1-I*t`
with `pure` the indicator of `χ = normPow (I*t)`. -/
structure Law : Prop extends AnalyticLaw χ.euler (signedSpectrum (χ.m H ι) χ.pure) where
  tempered : χ.euler.Tempered
  spectrum : χ.euler.HasSpectrum (χ.m H ι) χ.pure
  finite (t) : FiniteDimensional ℂ (χ.eigenspace H ι t)
  central (t : ℝ) : χ.euler.L.ord (1/2 + I*t) = χ.m H ι t
  zeros {s : ℂ} : 0 < s.re → s.re < 1 → χ.euler.L s = 0 → s.re = 1/2

lemma law_of_spectrum (ha : SpectralAnalyticTheorem) (ht : χ.euler.Tempered)
    (hs : χ.euler.HasSpectrum (χ.m H ι) χ.pure)
    (hf : ∀ t, FiniteDimensional ℂ (χ.eigenspace H ι t)) : Law H ι χ := by
  let h := ha ht hs
  exact ⟨h, ht, hs, hf, h.central ht, h.strip_zero ht⟩

include hχ in
theorem law [Stabilizers K] [FullLocal K] [Picard K] [Comparisons K]
    [HarmonicLaw H] [EulerBounds K] (ha : SpectralAnalyticTheorem) : Law H ι χ := by
  have he := (Comparisons.comparison (K := K) ι χ hχ).euler
  let X := (χ.picX K ι hχ).urep
  have hX : X.cl.dual = χ.picE K ι hχ := congrArg _ (URep.Class.urep_cl _)
  apply law_of_spectrum H ι χ ha
  · rw [← he]
    exact EulerBounds.tempered _
  · have hm : H.twistedMult (KF K ι) X = χ.m H ι := by
      funext t
      exact (χ.intertwining H ι hχ t).some.finrank_eq
    rw [← he, ← χ.pic_timeMult K ι hχ, ← hm]
    change HasSpectrum _ _ (χ.picE K ι hχ).timeMult
    rw [← hX]
    exact HarmonicLaw.spectrum X
  · intro t
    have := HarmonicLaw.finite (H := H) (KF K ι) X t
    exact (χ.intertwining H ι hχ t).some.finiteDimensional

end OAI.NumberTheory.Langlands.HeckeChar
