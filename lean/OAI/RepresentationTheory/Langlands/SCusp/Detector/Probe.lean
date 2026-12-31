module

public import OAI.RepresentationTheory.Langlands.SCusp.CuspExist
public import OAI.RepresentationTheory.Langlands.SCusp.Eigenshape
import OAI.NumberTheory.Langlands.SmRep.Span

/-!
# Producing supercuspidals via probing characters
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ

variable {K : Type} [NontriviallyNormedField K]
  {n : ℕ}

open SmRep Filter _root_.Topology

/-- A compact subgroup character trivial on scalars, detecting
all proper binary unipotent radicals. -/
structure Detector {n : ℕ} (H : Subgroup (MGL n K)) (χ : H →* ℂˣ) : Prop where
  compact : IsCompact (H : Set (MGL n K))
  smooth : ∀ᶠ g in 𝓝 (1 : MGL n K), ∃ h : g ∈ H, χ ⟨g, h⟩ = 1
  scalar (x : H) (z : Kˣ) : x.val = MGL.scalar (Fin n) z → χ x = 1
  detect (a b : ℕ) (h : a+b=n) : 0 < a → 0 < b → ∀ g : MGL n K,
    ∃ x : H, g * x.val * g⁻¹ ∈ (Blocks.bin a b h).unipotent K ∧ χ x ≠ 1

namespace Detector

open Matrix.GeneralLinearGroup (scalar_commute)
variable {H : Subgroup (MGL n K)} {χ : H →* ℂˣ}

lemma isOpen (d : Detector H χ) : IsOpen (H : Set (MGL n K)) :=
  H.isOpen_of_mem_nhds (g := 1) (d.smooth.mono (fun _ h => h.choose))

lemma continuous (d : Detector H χ) : Continuous χ := by
  apply continuous_of_continuousAt_one χ
  refine continuousAt_const (y := (1 : ℂˣ)) |>.congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually d.smooth] with g hg
  exact hg.choose_spec.symm

lemma exists_cuspidal (d : Detector H χ) :
    ∃ π : SmRep (MGL n K), π.Irred ∧ Cuspidal π ∧ HasCentral π 1 := by
  let z := MGL.scalar (Fin n) (R := K)
  let α : H × Kˣ →* MGL n K := {
    toFun := fun w => w.1.val * z w.2
    map_one' := by simp
    map_mul' := by
      rintro ⟨a,x⟩ ⟨b,y⟩
      change (_ * _) * z (x*y) = _
      rw [map_mul, ← mul_assoc, mul_assoc _ b.val, ← scalar_commute x b.val]
      simp [mul_assoc, z]
  }
  let β := χ.comp (MonoidHom.fst H Kˣ)
  have hk : ∀ w, α w = 1 → β w = 1 := by
    rintro ⟨a,x⟩ he
    change _ * z x = 1 at he
    apply d.scalar a x⁻¹
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left he
  have hy : ∀ᶠ g in 𝓝 (1 : MGL n K), ∃ x, α x = g ∧ β x = 1 := by
    filter_upwards [d.smooth] with g hg
    exact ⟨(⟨g,hg.choose⟩, 1), show g * z 1 = g by simp, hg.choose_spec⟩
  obtain ⟨π,v,hπ,hv,e⟩ := realize α β hk hy
  have eig (a : H) : π.ρ a.val v = (χ a : ℂ) • v := by
    have he : π.ρ (a.val * z 1) v = _ := e (a,1)
    rwa [map_one, mul_one] at he
  have span (w : π) : w ∈ π.span {v} := by rw [hπ.span hv]; trivial
  refine ⟨π,hπ,?_,?_⟩
  · intro a b h ha hb L hL
    have kill (g) : L (π.ρ g v) = 0 := by
      obtain ⟨x, hx, hn⟩ := d.detect a b h ha hb g
      have e' := hL _ hx (π.ρ g v)
      rw [← π.ρ_mul, inv_mul_cancel_right, π.ρ_mul, eig, map_smul, map_smul,
        smul_eq_mul] at e'
      by_contra hn'
      apply hn
      exact Units.ext (mul_right_cancel₀ hn' (by rw [e', Units.val_one, one_mul]))
    ext w
    obtain ⟨ι, _, c, g, rfl⟩ := exists_sum_of_mem_span_singleton (span w)
    simp [kill]
  · intro x w
    have he : π.ρ (1 * z x) v = (χ 1 : ℂ) • v := e (1,x)
    rw [one_mul, map_one, Units.val_one, one_smul] at he
    have he' (g) : π.ρ (z x) (π.ρ g v) = π.ρ g v := by
      rw [← π.ρ_mul, scalar_commute, π.ρ_mul, he]
    obtain ⟨ι, _, c, g, rfl⟩ := exists_sum_of_mem_span_singleton (span w)
    change π.ρ (z x) _ = _
    simp [he']

end Detector
end OAI.RepresentationTheory.Langlands.SCusp
