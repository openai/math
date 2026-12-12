module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ApproximationScale
public import OAI.NumberTheory.Transcendence.Torsion.Summand
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Certificates for tensor-product orbits

A certificate describes the complex span of an orbit by a summand with
controlled integral frames. The corresponding 2-adic orbit matrices
have determinants dividing a subpower bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitBounds

open Filter Matrix Groups
open scoped Pointwise

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Controlled frames (including their complements). -/
structure SubpowerFrame (s : ApproximationScale ℕ) (B : ℕ → GL I ℤ) : Prop where
  forward (i j : I) : s.Subpower fun k => (B k).val i j
  inverse (i j : I) : s.Subpower fun k => (B k)⁻¹.val i j

/-- The 2-adic orbit contains rows whose determinant divides a fixed integer. -/
def OrbitIndexBound (W : Summand I) (v : I → ℤ_[2]) (Γ : Subgroup (GL I ℤ_[2])) (d : ℤ) : Prop :=
  ∃ g : W.s → Γ,
    (of fun j => W.coord.map (Int.castRingHom ℤ_[2]) *ᵥ ((g j).val.val *ᵥ v)).det ∣ (d : ℤ_[2])

/-- A common orbit basis and a subpower bound on the orbit index along the ultrafilter. -/
def OrbitCertificate (s : ApproximationScale ℕ) (H : ℕ → Subgroup (GL I ℂ)) (Γ : ℕ → Subgroup (GL I ℤ_[2]))
    (e : I → ℤ) : Prop :=
  ∃ (J : Finset I) (B : ℕ → GL I ℤ) (d : ℕ → ℤ),
    SubpowerFrame s B ∧ s.Subpower d ∧
    ∀ᶠ k in s.u,
      (Summand.mk (B k) J).over ℂ =
          Submodule.span ℂ (SetLike.coe (H k) • ({fun i => (e i : ℂ)} : Set (I → ℂ))) ∧
      d k ≠ 0 ∧ OrbitIndexBound ⟨B k, J⟩ (fun i => (e i : ℤ_[2])) (Γ k) (d k)

def TensorOrbitCertificates (s : ApproximationScale ℕ) (H : ℕ → Subgroup (GL I ℂ)) (Γ : ℕ → Subgroup (GL I ℤ_[2]))
    (t : TensorExpr) : Prop :=
  ∀ e, OrbitCertificate s (fun k => (H k).map t.eval) (fun k => (Γ k).map t.eval) e

lemma OrbitIndexBound.mono {W : Summand I} {v Γ d} (h : OrbitIndexBound W v Γ d)
    {Γ' : Subgroup (GL I ℤ_[2])} (le : Γ ≤ Γ') : OrbitIndexBound W v Γ' d := by
  obtain ⟨g, hg⟩ := h
  exact ⟨fun j => ⟨(g j).1, le (g j).2⟩, hg⟩

variable {s : ApproximationScale ℕ} {H : ℕ → Subgroup (GL I ℂ)} {Γ Γ' : ℕ → Subgroup (GL I ℤ_[2])}

lemma OrbitCertificate.mono {e} (h : OrbitCertificate s H Γ e) (le : ∀ᶠ k in s.u, Γ k ≤ Γ' k) :
    OrbitCertificate s H Γ' e := by
  obtain ⟨J, B, d, hB, hd, h⟩ := h
  refine ⟨J, B, d, hB, hd, ?_⟩
  filter_upwards [h, le] with k hk lk
  exact ⟨hk.1, hk.2.1, hk.2.2.mono lk⟩

lemma TensorOrbitCertificates.mono {t} (h : TensorOrbitCertificates s H Γ t) (le : ∀ᶠ k in s.u, Γ k ≤ Γ' k) :
    TensorOrbitCertificates s H Γ' t :=
  fun e => (h e).mono (le.mono fun _k lk => Subgroup.map_mono lk)

end OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitBounds
