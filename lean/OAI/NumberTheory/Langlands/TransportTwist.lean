module

public import OAI.NumberTheory.Langlands.BZ.Transport
public import OAI.NumberTheory.Langlands.BZ.LetterBasic
public import OAI.NumberTheory.Langlands.ContinuousRingEquivChar
public import OAI.NumberTheory.Langlands.BZ.Whittaker
import OAI.NumberTheory.Langlands.BZ.WhittakerBasic
import OAI.NumberTheory.Langlands.ParabolicMap
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.AbsDegree
import OAI.NumberTheory.Langlands.SmRep.PullMore
import OAI.NumberTheory.Langlands.SmRep.Conjugate
import OAI.NumberTheory.Langlands.SmRep.TwistBasic

/-!
# Transport of twists and Whittaker models
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

/-! General character compatibilities (also archimedean). -/

section

variable {K : Type} [NontriviallyNormedField K] {L : Type} [NontriviallyNormedField L]
variable (e : ContinuousRingEquiv K L)
variable [LocalFld K] [LocalFld L]

namespace ContinuousRingEquiv

lemma isometry : Isometry e :=
  e.toRingHom.isometry_of_continuous_local e.continuous

lemma norm_apply (x : K) : ‖e x‖ = ‖x‖ :=
  e.isometry.norm_map_of_map_zero (map_zero e) x

include e

private lemma absDegree_dvd : absDegree K ∣ absDegree L := by
  let := e.toRingHom.toAlgebra
  let : NormSMulClass K L := ⟨fun x y => by
    change ‖e x * y‖ = _
    rw [norm_mul, norm_apply]⟩
  exact ⟨_, (absDegree_mul_finrank K L).symm⟩

lemma absDegree_eq : absDegree K = absDegree L :=
  Nat.dvd_antisymm e.absDegree_dvd e.symm.absDegree_dvd

lemma modulus_apply (x : K) : modulus L (e x) = modulus K x := by
  ext
  rw [coe_modulus, coe_modulus, norm_apply, e.absDegree_eq]

end ContinuousRingEquiv

namespace LocalChar

lemma transport_normPow (s : ℂ) : transport e (normPow K s) = normPow L s := by
  apply ContinuousMonoidHom.ext
  intro x
  apply Units.ext
  rw [transport_apply, coe_normPow, coe_normPow, ContinuousRingEquiv.val_units,
    ContinuousRingEquiv.modulus_apply]

@[simp] lemma exponent_transport (χ : LocalChar K) :
    (transport e χ).exponent = χ.exponent := by
  apply exponent_eq
  intro x
  rw [transport_apply, norm_apply, ContinuousRingEquiv.val_units,
    ContinuousRingEquiv.modulus_apply]

lemma transport_unitaryPart (χ : LocalChar K) :
    transport e χ.unitaryPart = (transport e χ).unitaryPart := by
  simp [unitaryPart, div_eq_mul_inv, transport_normPow]

end LocalChar

end

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {L : Type} [NontriviallyNormedField L]
variable (e : ContinuousRingEquiv K L) {n : ℕ}

section
variable (π : SmRep (MGL n K))

lemma transportRep_ρ (g : MGL n L) (v : π) :
    (transportRep e π).ρ g v = π.ρ (e.symm.mgl g) v := rfl

@[simp] lemma transportRep_symm_transportRep :
    transportRep e.symm (transportRep e π) = π := by
  rw [← transportRep_trans, ContinuousRingEquiv.self_trans_symm, transportRep_refl]

@[simp] lemma transportRep_transportRep_symm (τ : SmRep (MGL n L)) :
    transportRep e (transportRep e.symm τ) = τ :=
  transportRep_symm_transportRep e.symm τ

variable {π}

lemma HasCentral.transport {χ : LocalChar K} (h : HasCentral π χ) :
    HasCentral (transportRep e π) (χ.transport e) := by
  intro a v
  rw [transportRep_ρ, ContinuousRingEquiv.mgl_scalar, h _, LocalChar.transport_apply]

lemma _root_.OAI.NumberTheory.Langlands.SmRep.IsIso.transportRep {σ : SmRep (MGL n K)} (h : π.IsIso σ) :
    (transportRep e π).IsIso (transportRep e σ) :=
  h.pull _

lemma _root_.OAI.NumberTheory.Langlands.SmRep.Irred.transportRep (h : π.Irred) :
    (transportRep e π).Irred :=
  h.pull (e.symm.mgl (n := n)).surjective

@[simp] lemma irred_transportRep_iff :
    (transportRep e π).Irred ↔ π.Irred :=
  ⟨fun h => by simpa using h.transportRep e.symm, fun h => h.transportRep e⟩

variable (π)

lemma transportRep_conjugate :
    transportRep e π.conjugate = (transportRep e π).conjugate := rfl

private lemma pull_dual_equiv
    {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] (e : H ≃ₜ* G) (π : SmRep G) :
    (π.dual.pull (e : H →ₜ* G)).IsIso (π.pull (e : H →ₜ* G)).dual :=
  (π.dualPullIso (f := (e : H →ₜ* G)) e.toHomeomorph.isOpenMap).isIso

lemma transportRep_dual :
    (transportRep e π.dual).IsIso (transportRep e π).dual :=
  pull_dual_equiv (e.symm.mgl (n := n)) π

lemma transportRep_detTwist [LocalFld K] [IsUltrametricDist K] [LocalFld L] [IsUltrametricDist L]
    (χ : LocalChar K) :
    transportRep e (π.detTwist χ) = (transportRep e π).detTwist (χ.transport e) := by
  apply SmRep.mk_ext
  intro g x
  change (χ (MGL.det (e.symm.mgl g)) : ℂ) • π.ρ (e.symm.mgl g) x =
    ((χ.transport e) (MGL.det g) : ℂ) • π.ρ (e.symm.mgl g) x
  rw [ContinuousRingEquiv.det_mgl, LocalChar.transport_apply]

end

namespace Irr

variable (x : Irr K)

lemma repAt_transport (h : x.rank = n) :
    ((x.transport e).repAt h).IsIso (transportRep e (x.repAt h)) := by
  subst n; exact x.rep_transport e

lemma transport_conjugate : x.conjugate.transport e = (x.transport e).conjugate := by
  rw [conjugate, transport_ofRep _ x.irred.conjugate, transport,
    conjugate_ofRep (x.irred.transportRep e), transportRep_conjugate]

lemma transport_dual [LocalFld K] [IsUltrametricDist K] [BasicTheory K] :
    x.dual.transport e = (x.transport e).dual := by
  rw [dual, transport_ofRep _ x.irred_dual, transport, dual_ofRep (x.irred.transportRep e)]
  exact ofRep_congr (transportRep_dual e _)

lemma transport_hermDual [LocalFld K] [IsUltrametricDist K] [BasicTheory K] :
    x.hermDual.transport e = (x.transport e).hermDual := by
  rw [hermDual, hermDual, transport_conjugate, transport_dual]

variable [LocalFld K] [LocalFld L]

omit [LocalFld L] in
@[simp] lemma central_transport : (x.transport e).central = x.central.transport e :=
  (x.transport e).central_eq ((x.hasCentral.transport e).of_iso (x.rep_transport e).symm)

@[simp] lemma slope_transport : (x.transport e).slope = x.slope := by simp [slope]

omit [LocalFld K] [LocalFld L] in
@[simp] lemma transport_one : transport e 1 = 1 := eq_one_of_rank_zero rfl

variable [IsUltrametricDist K] [IsUltrametricDist L]

lemma transport_twist (χ : LocalChar K) :
    (x.twist χ).transport e = (x.transport e).twist (χ.transport e) := by
  rw [twist, transport_ofRep _ (x.irred.detTwist χ), transport,
    twist_ofRep (x.irred.transportRep e), transportRep_detTwist]

lemma transport_nu (s : ℂ) : (x.nu s).transport e = (x.transport e).nu s := by
  rw [nu, nu, transport_twist, LocalChar.transport_normPow]

lemma transport_ofChar (χ : LocalChar K) :
    (ofChar χ).transport e = ofChar (χ.transport e) := by simp [eq_ofChar_iff]

end Irr

lemma UPCusp.transport_toLetter (x : UPCusp K) :
    x.toLetter.transport e = (x.transport e).toLetter := rfl

lemma Letter.transport_shift (x : Letter K) (r : ℝ) :
    (x.shift r).transport e = (x.transport e).shift r := rfl

lemma Seg.letters_transport (s : Seg K) :
    (s.transport e).letters = s.letters.map (Letter.transport e) := by
  simp only [letters, List.map_map]
  rfl

section
variable [LocalFld K] [IsUltrametricDist K] [LocalFld L] [IsUltrametricDist L]

namespace UPCusp

variable (x : UPCusp K)

lemma transport_twist {χ : LocalChar K} (hχ : χ.IsUnitary) :
    (x.twist χ).transport e = (x.transport e).twist (χ.transport e) := by
  apply ext
  rw [toIrr_transport, toIrr_twist _ hχ,
    toIrr_twist _ ((LocalChar.transport_isUnitary_iff e χ).mpr hχ),
    Irr.transport_twist, toIrr_transport]

lemma transport_ofChar (χ : LocalChar K) (h : χ.IsUnitary) :
    (ofChar χ h).transport e =
      ofChar (χ.transport e) ((LocalChar.transport_isUnitary_iff e χ).mpr h) :=
  ext (Irr.transport_ofChar e χ)

lemma transport_dual [BasicTheory K] [BasicTheory L] :
    x.dual.transport e = (x.transport e).dual := by
  apply ext
  rw [toIrr_transport, toIrr_dual, toIrr_dual, Irr.transport_dual, toIrr_transport]

end UPCusp

namespace Letter

variable (x : Letter K)

lemma toIrr_transport : (x.transport e).toIrr = x.toIrr.transport e := by
  rw [toIrr, toIrr, Irr.transport_nu, base_transport, exp_transport, UPCusp.toIrr_transport]

lemma transport_twist (χ : LocalChar K) :
    (x.twist χ).transport e = (x.transport e).twist (χ.transport e) := by
  apply toIrr_injective
  rw [toIrr_transport, toIrr_twist, toIrr_twist, Irr.transport_twist, toIrr_transport]

lemma transport_ofChar (χ : LocalChar K) :
    (ofChar χ).transport e = ofChar (χ.transport e) := by
  apply toIrr_injective
  rw [toIrr_transport, toIrr_ofChar, toIrr_ofChar, Irr.transport_ofChar]

lemma transport_dual [BasicTheory K] [BasicTheory L] :
    x.dual.transport e = (x.transport e).dual :=
  Letter.ext (x.base.transport_dual e) rfl

end Letter

namespace Seg

variable (s : Seg K)

lemma transport_twist (χ : LocalChar K) :
    (s.twist χ).transport e = (s.transport e).twist (χ.transport e) :=
  ext (s.toLetter.transport_twist e χ) rfl

lemma transport_dual [BasicTheory K] [BasicTheory L] :
    s.dual.transport e = (s.transport e).dual :=
  ext (s.toLetter.transport_dual e) rfl

end Seg

end

/-! Whittaker compatibility -/

lemma simpleSum_mgl (g : MGL n K) : MGL.simpleSum (e.mgl g) = e (MGL.simpleSum g) :=
  MGL.simpleSum_map e.toRingHom g

variable {π : SmRep (MGL n K)} {ψ : AddCharacter K}

lemma wh_transport (π : SmRep (MGL n K)) (ψ : AddCharacter K) :
    wh (ψ.transport e) (transportRep e π) = wh ψ π := by
  apply Submodule.ext
  intro F
  rw [mem_wh, mem_wh]
  constructor
  · intro h u hu v
    specialize h (e.mgl u) (MGL.map_mem_unip e.toRingHom hu) v
    rwa [transportRep_ρ, ContinuousRingEquiv.mgl_symm_mgl, AddCharacter.transport_apply,
      simpleSum_mgl, ContinuousRingEquiv.symm_apply_apply] at h
  · intro h u hu v
    rw [transportRep_ρ, h (e.symm.mgl u) (MGL.map_mem_unip e.symm.toRingHom hu),
      simpleSum_mgl, AddCharacter.transport_apply]

lemma whittaker_transport {W : MGL n K → ℂ} (h : W ∈ Whittaker ψ π) :
    (fun g => W (e.symm.mgl g)) ∈ Whittaker (ψ.transport e) (transportRep e π) := by
  refine Whittaker_induction
    (motive := fun W => (fun g => W (e.symm.mgl g)) ∈ Whittaker (ψ.transport e) (transportRep e π))
    ?_ (Submodule.zero_mem _) (fun h₁ h₂ => Submodule.add_mem _ h₁ h₂)
    (fun c _ h => Submodule.smul_mem _ c h) h
  intro f v
  have hf : f.val ∈ wh (ψ.transport e) (transportRep e π) := by
    rw [wh_transport]
    exact f.property
  exact whittaker_mem hf v

lemma mem_whittaker_transport_iff (W : MGL n L → ℂ) :
    W ∈ Whittaker (ψ.transport e) (transportRep e π) ↔
      (fun g => W (e.mgl g)) ∈ Whittaker ψ π :=
  ⟨fun h => by simpa using whittaker_transport e.symm h,
    fun h => by simpa using whittaker_transport e h⟩

namespace Irr

lemma Generic.transport {x : Irr K} (hx : x.Generic) : (x.transport e).Generic := by
  obtain ⟨ψ, hψ, hx⟩ := hx
  refine ⟨ψ.transport e, by simpa, ?_⟩
  rwa [wh_ne_bot_iff_of_iso (x.rep_transport e), wh_transport]

@[simp] lemma generic_transport_iff (x : Irr K) : (x.transport e).Generic ↔ x.Generic :=
  ⟨fun h => by simpa using h.transport e.symm, fun h => h.transport e⟩

lemma whittaker_rep_transport_iff (x : Irr K) (W : MGL x.rank L → ℂ) :
    W ∈ Whittaker (ψ.transport e) (x.transport e).rep ↔
      (fun g => W (e.mgl g)) ∈ Whittaker ψ x.rep := by
  rw [Whittaker_congr (x.rep_transport e), mem_whittaker_transport_iff]
  rfl

lemma whittaker_repAt_transport_iff (x : Irr K) (h : x.rank = n) (W : MGL n L → ℂ) :
    W ∈ Whittaker (ψ.transport e) ((x.transport e).repAt h) ↔
      (fun g => W (e.mgl g)) ∈ Whittaker ψ (x.repAt h) := by
  subst n; exact x.whittaker_rep_transport_iff e W

end Irr

end OAI.NumberTheory.Langlands.BZ
