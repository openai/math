module

public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.DegreeOne
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.PNT.Consequences

/-!
Absolute Galois Frobenius density interface. Use `.target` when deleting thin
sets, since it provides a prime-weighted positive-density witness. For cofinite
conditions see `.frequently`, `.dense`, `.dense_arithmetic`, `.dense_geometric`.

Convention: `v.loc.galMap` is one chosen localization map. Frobenius elements
also include conjugates of its values. `.target` uses arithmetic Frobenius.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT
open Set _root_.Filter

/-- Some simultaneous conjugate of all local arithmetic Frobenius lifts in U. -/
def Hits {F : Type} [Field F] [NumberField F] (U : Set (AbsGal F)) (v : FinPlace F) : Prop :=
  ∃ g : AbsGal F, ∀ τ : AbsGal v.Comp, AbsGal.degree _ τ = Multiplicative.ofAdd 1 →
    g * v.loc.galMap τ * g⁻¹ ∈ U

class FrobeniusDensity : Prop where
  target {F : Type} [Field F] [NumberField F] {U : Set (AbsGal F)}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ (w : FinPlace F → ℝ) (d : ℝ), 0 < d ∧ HasPNT (ideals F) w d ∧
      (∀ v, 0 ≤ w v) ∧ (∀ v, w v ≤ 1) ∧ ∀ v, w v ≠ 0 → v.q = v.p.val ∧ Hits U v

namespace FrobeniusDensity

variable [FrobeniusDensity]
  {F : Type} [Field F] [NumberField F] {s : Set (FinPlace F)}

theorem frequently {U : Set (AbsGal F)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ᶠ v in degreeOne F, Hits U v := by
  obtain ⟨w, d, hd, hp, -, -, hs⟩ := target ho hne
  intro hn
  apply hp.frequently hd.ne'
  filter_upwards [eventually_degreeOne_iff.mp hn] with v hv hv'
  exact hv (hs v hv').1 (hs v hv').2

theorem dense (hs : s ∈ degreeOne F) (τ : ∀ v : FinPlace F, AbsGal v.Comp)
    (hτ : ∀ v ∈ s, AbsGal.degree _ (τ v) = Multiplicative.ofAdd 1) :
    Dense {σ : AbsGal F | ∃ v ∈ s, ∃ g, σ = g * v.loc.galMap (τ v) * g⁻¹} := by
  refine dense_iff_inter_open.mpr ?_
  intro U ho hne
  obtain ⟨v, ⟨g, hg⟩, hv⟩ := ((frequently ho hne).and_eventually
    (show ∀ᶠ v in degreeOne F, v ∈ s from hs)).exists
  exact ⟨_, hg _ (hτ v hv), v, hv, g, rfl⟩

theorem dense_arithmetic (hs : s ∈ degreeOne F) :
    Dense {σ : AbsGal F | ∃ v ∈ s, ∃ g, σ = g * v.loc.galMap (AbsGal.aFrob _) * g⁻¹} :=
  dense hs _ (fun _ _ => AbsGal.degree_aFrob _)

theorem dense_geometric (hs : s ∈ degreeOne F) :
    Dense {σ : AbsGal F | ∃ v ∈ s, ∃ g, σ = g * v.loc.galMap (AbsGal.gFrob _) * g⁻¹} := by
  refine dense_iff_inter_open.mpr ?_
  rintro U ho ⟨x, hx⟩
  obtain ⟨_, hm, v, hv, g, rfl⟩ := dense_iff_inter_open.mp (dense_arithmetic hs) _
    (ho.preimage continuous_inv) ⟨x⁻¹, by simpa⟩
  exact ⟨_, mem_preimage.mp hm, v, hv, g, by simp [AbsGal.gFrob, mul_assoc]⟩

end OAI.NumberTheory.Langlands.PNT.FrobeniusDensity
