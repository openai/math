module
public import OAI.NumberTheory.Langlands.WD.Results
import OAI.NumberTheory.Langlands.WD.PureConsequences
import OAI.NumberTheory.Langlands.WD.PureTheoryClosure
import OAI.NumberTheory.Langlands.WD.EndpointCriterionClosure

/-!
# Reconstruction at a specified Frobenius lift

Variant of `Results.reconstruct` for arbitrary lift rather than the
one fixed by `WeilDegree.frob`, by specializing to a cyclic group
for the purity assertion.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD.Results

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {A B : WD k W} {s : Scale k} {w : ℝ}

/-- P7 two:d:reconstruct, at any lift. -/
public theorem reconstructAt (φ : W) (hφ : deg φ = 1)
    (hp : A.PureFor s w) (hd : A.r.dim ≤ B.r.dim)
    (h₁ : B.coinv.roots φ ≤ A.coinv.roots φ)
    (h₂ : B.ker.roots φ ≤ A.ker.roots φ)
    (hc : B.c2 ≤ A.c2) :
    B.coinv.roots φ = A.coinv.roots φ ∧
    B.ker.roots φ = A.ker.roots φ ∧
    B.PureFor s w ∧
    (A.Fss → Module.End.IsSemisimple (B.coinv.ρ φ) →
      (∀ g, 0 < deg g → A.coinv.char g = B.coinv.char g) → A.Iso B) := by
  have := endpointCriterion
  let := cyclic (q W) one_lt_q
  let f := zpowersHom W φ
  have hf : Compatible f := by
    refine ⟨continuous_of_discreteTopology, 1, by rw [pow_one]; rfl, fun n => ?_⟩
    change deg (φ ^ deg n) = _
    rw [deg_zpow, hφ, Nat.cast_one, one_mul, mul_one]
  have he : f (frob _) = φ := by
    change φ ^ deg (frob (Multiplicative ℤ)) = _
    rw [deg_frob, zpow_one]

  have r := reconstruct_of_endpoints (D := A.comp f hf) (D' := B.comp f hf)
    (pureFor_comp.mpr hp)
  simp only [r_comp, c2, ← comp_tensor, coinv_comp, ker_comp, FRep.dim_comp,
    FRep.roots_comp, he, pureFor_comp] at r
  obtain ⟨x, y, z⟩ := r hd h₁ h₂ hc
  refine ⟨x, y, z, fun ha hb ht => ?_⟩

  have := pureTheory
  have hn : deg φ ≠ 0 := hφ ▸ one_ne_zero
  have hs := (B.openKer_coinv.semisimple_iff_of_deg_ne_zero hn).mpr hb
  exact (hp.iso_iff_coinv z).mpr ((ha.coinv.iso_iff_char_pos hs).mpr ht)

end OAI.NumberTheory.Langlands.WD.Results
