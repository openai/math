module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.Theorem
public import OAI.NumberTheory.Transcendence.MumfordTate.E.Qualitative
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ComparisonTheorem
import OAI.NumberTheory.Transcendence.MumfordTate.E.Native
import OAI.NumberTheory.Transcendence.MumfordTate.E.Recognition
import OAI.NumberTheory.Transcendence.Groups.RSys.Stable
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Theorem E assembly

Includes the stable flag, coordinate lattice and group coherence checks.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

noncomputable section

open Groups Matrix
open scoped TensorProduct

variable {K : IntermediateField ℚ ℂ}
  {n u m : Type} [DecidableEq n] [Fintype n]
  [DecidableEq u] [Fintype u] [DecidableEq m] [Fintype m]
  {X : Sys K n} {j : Matrix n u ℚ} {q : Matrix m u ℚ}

private lemma induced_exists (he : X.Etale) (hf : StableFlag X j q) :
    ∃! A, Induced X j q A := by
  have hj (p : Nat.Primes) : Function.Injective (j.map (algebraMap ℚ ℚ_[p])).mulVec := by
    rw [← mat_ker_eq_bot, ← vecSpan_ker, (mat_ker_eq_bot _).mpr hf.inj, vecSpan_bot]
  have hq (p : Nat.Primes) : Function.Surjective (q.map (algebraMap ℚ ℚ_[p])).mulVec := by
    rw [← mat_range_eq_top, ← vecSpan_range, (mat_range_eq_top _).mpr hf.surj, vecSpan_top]
  choose D hD using fun p => exists_lift_gl (he.rhoAdicHom p).toMonoidHom (hj p)
    (fun σ => by rw [← vecSpan_range]; exact hf.upper _ _)
  choose A hA using fun p => exists_desc_gl (D p) (hq p)
    (fun σ => by
      have hm := hf.lower p σ
      rw [vecSpan_map, vecSpan_ker] at hm
      have := hm.comap (hD p σ)
      rwa [Submodule.comap_map_eq_of_injective (by exact hj p)] at this)
  have hs : Induced X j q A := fun p σ => ⟨_, (hD p σ).symm, (hA p σ).symm⟩
  refine ⟨A, hs, fun B hb => funext fun p => MonoidHom.ext fun σ => Units.ext ?_⟩
  obtain ⟨E,eb,eq⟩ := hb p σ
  refine mat_cancel_right (hq p) ?_
  rw [eq, ← hA, mat_cancel_left (hj p) (eb.symm.trans (hD p σ).symm)]

open Arith.Local

private lemma entry_bound {p : Nat.Primes} {g : GL n ℚ_[p]}
    (h : PreservesStandard g) (i j : n) : ‖g.val i j‖ ≤ 1 := by
  have := h (Pi.single j 1) (fun k => by rw [Pi.single_apply]; split <;> simp) i
  rwa [mulVec_single_one] at this

private lemma preserves (ρ : GK K →* GL n ZHat) (p : Nat.Primes) (σ : GK K) :
    PreservesStandard (localRep ρ p σ) := by
  intro v hv i
  let w : n → ℤ_[p] := fun i => ⟨_, hv i⟩
  let M := (ρ σ).val.map (ZHat.proj p)
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  change ‖(M.map e *ᵥ e ∘ w) i‖ ≤ 1
  rw [← e.map_mulVec]
  exact ((M *ᵥ w) i).property

private lemma std_inj (p : Nat.Primes) :
    Function.Injective (GeneralLinearGroup.map (n := n) (stdEmb p)) :=
  fun _ _ h => Units.ext (Matrix.map_injective (stdEmb p).injective (congrArg Units.val h))

private lemma monodromy [NumberField K]
    (g : G.ComparisonTheorem) (e : GeometricTheorem (Geometric Deep.comparisonPP))
    (hx : Geometric Deep.comparisonPP K X) : Monodromy X := by
  have c := (g.conclusions X hx).results
  have hi := e.integralizable _ (etGeo_et hx)
  refine ⟨hi, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨ρ,b,_,hb⟩ := hi
    refine ⟨b, fun p σ => ?_⟩
    intro b'
    suffices b'⁻¹ * X.rhoAdic p σ * b' = localRep ρ p σ by rw [this]; apply preserves
    have h : GeneralLinearGroup.map (stdEmb p) b' = GeneralLinearGroup.map (algebraMap ℚ ℂ) b := by
      ext i k
      change stdEmb p (algebraMap ℚ _ (b.val i k)) = algebraMap ℚ ℂ (b.val i k)
      simp
    apply std_inj p
    simp only [et_T] at hb
    rw [map_mul, map_mul, map_inv, c.etale.map_rhoAdic, h, hb]
    change _ = realize ρ p σ
    group
  · intro ρ h
    -- as in MumfordTate.Residual.Law
    refine le_antisymm (zSubgroupClosureOver_minimal
      (Set.iUnion_subset fun p => Set.range_subset_iff.mpr fun σ =>
        h p σ ▸ X.rho_mem_group p σ)
      X.zClosed_group X.definedOver_group) ?_
    let p : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [← c.etGroup_eq p]
    exact zSubgroupClosure_minimal (Set.range_subset_iff.mpr fun σ =>
      h p σ ▸ realize_mem_piGroup ρ p σ) (piGroup_closed ρ)
  · intro ρ
    refine forall_congr' fun p => forall_congr' fun σ => ?_
    rw [← (std_inj p).eq_iff, c.etale.map_rhoAdic]
    rfl
  · intro u m _ _ _ _ j q hf
    refine ⟨induced_exists c.etale hf, fun A ha h => ?_⟩
    exact nativeCheck _ e K n m u X hx c.etale (fun p σ => A p σ) j q
      ⟨hf.inj, hf.surj, ha, fun p σ => entry_bound (h p σ)⟩
  · intro h
    refine nativeCheck _ e K n n n X hx c.etale X.rhoAdic 1 1
      ⟨minj_one, msurj_one, ?_, fun p σ => entry_bound (h p σ)⟩
    exact fun p σ => ⟨X.rhoAdic p σ, by simp, by simp⟩

private lemma tensorCompletion (W : Summand n) : TensorCompletion W := by
  refine ⟨fun x => (W.map_mem_over_iff (Int.castRingHom ℚ) Int.cast_injective x).symm, ?_⟩
  let e : W.over ℤ ≃ₗ[ℤ] W.s → ℤ := W.coordEquiv ℤ ℤ
  let f : W.over ZHat ≃ₗ[ZHat] W.s → ZHat := W.coordEquiv ZHat ZHat
  have bc := IsBaseChange.pi _ (fun _ : W.s => IsBaseChange.linearMap ℤ ZHat)
  refine ⟨.trans (LinearEquiv.baseChange ℤ ZHat _ _ e) (bc.equiv.trans f.symm), fun x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.trans_apply,
    IsBaseChange.equiv_tmul, one_smul]
  let g : ℤ →+ ZHat := (Int.castRingHom ZHat).toAddMonoidHom
  change mv W.incl (g ∘ e x) = g ∘ x.val
  rw [← mv_intCast_map]
  change g ∘ (e.symm (e x)).val = _
  rw [e.symm_apply_apply]

end

public theorem Theorem.assemblyStep (g : G.ComparisonTheorem)
    (e : Qualitative) (a : ExternalTheorem) :
    Theorem where
  qualitative _ _ _ _ _ _ hx := monodromy g e hx
  effective := a
  recognition := E.recognition
  tensor := tensorCompletion

end OAI.NumberTheory.Transcendence.MumfordTate.E
