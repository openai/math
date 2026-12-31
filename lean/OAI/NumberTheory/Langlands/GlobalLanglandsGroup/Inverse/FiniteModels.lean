module

public import OAI.NumberTheory.Langlands.SphericalClassification
public import OAI.NumberTheory.Langlands.Satake.Unramified
public import OAI.RepresentationTheory.Langlands.GK.API
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.BZ.Model
import OAI.NumberTheory.Langlands.BZ.Tilde
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.BZ.WhScale
import OAI.NumberTheory.Langlands.MaxK

/-!
# Finite Whittaker models for pole detection
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open RepresentationTheory.Langlands

open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ} {ψ : AddCharacter K}

lemma wh_rep [HasNonarchAdmissibility] (π : HilbDual (MGL n K)) (ψ : AddCharacter K) :
    Whittaker ψ π.toIrr.rep = Whittaker ψ π.rep.sm :=
  Whittaker_congr π.rep_toIrr

variable {p : Irr K} {W : MGL p.rank K → ℂ}

lemma dual_mem [GK.Theory] [BasicTheory K] (hw : W ∈ Whittaker ψ p.rep) :
    RS.tilde W ∈ Whittaker ψ⁻¹ p.dual.rep := by
  rw [Whittaker_congr p.rep_dual]
  exact tilde_mem p.irred p.admissible hw

lemma spherical_mem [GK.Theory] [BasicTheory K] [Satake.Classify]
    (hw : W ∈ Whittaker ψ p.rep) (hψ : ψ ≠ 1) (hc : ψ.conductor = 0)
    (hne : W ≠ 0)
    (hr : ∀ k ∈ maxK p.rank K, ∀ g, W (g * k) = W g) :
    p.Spherical ∧ Satake.SphWh ψ p.satake W := by
  have h : wh ψ p.rep ≠ ⊥ := by
    rw [Ne, ← Whittaker_eq_bot_iff]
    intro e
    rw [e, Submodule.mem_bot] at hw
    exact hne hw
  obtain ⟨L, hL⟩ := wh_ne_bot_iff_exists.mp h
  obtain ⟨v, rfl⟩ := exists_whFn p.irred p.admissible hψ hL hw
  have hv : v ∈ p.rep.fixed (maxK p.rank K) := fun k hk ↦
    whFn_injective p.irred hL (funext fun g ↦ by rw [← whFn_right, hr k hk])
  have hs : p.Spherical := by
    intro e
    rw [e, Submodule.mem_bot] at hv
    exact hne (by rw [hv, map_zero])
  exact ⟨hs, hψ, hc, Whittaker_isWhittaker hw, hs.data.hasSatake.hasEigen L hv⟩

omit [IsUltrametricDist K] in
lemma minus_one (h : p.Spherical) : p.central (-1) = 1 := by
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hm : scalar (Fin p.rank) (-1 : Kˣ) ∈ maxK p.rank K := by
    rw [show scalar (Fin p.rank) (-1 : Kˣ) =
        diag (fun _ : Fin p.rank ↦ (-1 : Kˣ)) from Units.ext rfl, diag_mem_maxK]
    simp
  have e := hv _ hm
  rw [p.hasCentral] at e
  exact Units.ext (smul_left_injective ℂ hn (e.trans (one_smul ℂ v).symm))

lemma exists_finite_wh [Satake.Classify] [Satake.Unramified]
    (hp : p.Generic) (hψ : ψ ≠ 1) :
    ∃ W ∈ Whittaker ψ p.rep, W 1 = 1 ∧ (p.Spherical → ψ.conductor = 0 →
      ∀ k ∈ maxK p.rank K, ∀ g, W (g * k) = W g) := by
  obtain ⟨L, hL⟩ := wh_ne_bot_iff_exists.mp ((Irr.generic_iff hψ).mp hp)
  have : ∃ v, whFn L v 1 ≠ 0 ∧
      (p.Spherical → ψ.conductor = 0 → v ∈ p.rep.fixed (maxK p.rank K)) := by
    by_cases h : p.Spherical ∧ ψ.conductor = 0
    · obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
      have hw : whFn L v ∈ Whittaker ψ p.rep := whittaker_mem L.prop v
      have hwh : Satake.SphWh ψ p.satake (whFn L v) :=
        ⟨hψ, h.2, Whittaker_isWhittaker hw, h.1.data.hasSatake.hasEigen L hv⟩
      exact ⟨v, fun e ↦ hn <| whFn_injective p.irred hL
        ((hwh.est.zero e).trans (map_zero _).symm), fun _ _ ↦ hv⟩
    · obtain ⟨v, hv⟩ : ∃ v, L.val v ≠ 0 := by
        by_contra! h
        exact hL (Subtype.ext (LinearMap.ext h))
      exact ⟨v, by rwa [whFn_one], fun a b ↦ False.elim (h ⟨a, b⟩)⟩
  obtain ⟨v, hn, hv⟩ := this
  have hw : whFn L v ∈ Whittaker ψ p.rep := whittaker_mem L.prop v
  refine ⟨(whFn L v 1)⁻¹ • whFn L v, Submodule.smul_mem _ _ hw, inv_mul_cancel₀ hn,
    fun hs hc k hk g ↦ ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, whFn_right, hv hs hc k hk]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
