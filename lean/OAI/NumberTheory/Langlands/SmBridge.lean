module

public import OAI.NumberTheory.Langlands.HilbRep.SmBasic
public import OAI.NumberTheory.Langlands.HilbRepDual
public import OAI.NumberTheory.Langlands.SmRep.TwistBasic
import OAI.Analysis.Langlands.HilbRepGram
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.HilbRep.Intertwines.SchurIso
import OAI.NumberTheory.Langlands.SmRep.Positive
import OAI.NumberTheory.Langlands.SmRep.Dual
import OAI.NumberTheory.Langlands.SmRep.Schur
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Locally profinite groups: admissible unitary and smooth representations

Relating unitary Hilbert representations and unitarizable smooth representations.
Also the compatibility of smooth vectors with twists and duals.
-/

public section

open InnerProductSpace Filter Topology

namespace OAI.NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma HilbRep.Unitary.sm_unitarizable {π : HilbRep G} (hu : π.Unitary) :
    π.sm.Unitarizable :=
  ⟨toCore (𝕜 := ℂ) (E := π.smSub), fun g x y => hu.inner g (π.smVal x) (π.smVal y)⟩

namespace SmRep

open Analysis.Langlands

open UniformSpace in
lemma exists_hilbRep (σ : SmRep G) (c : InnerProductSpace.Core ℂ σ)
    (hc : ∀ g x y, c.inner (σ.ρ g x) (σ.ρ g y) = c.inner x y) :
    ∃ π : HilbRep G, π.Unitary ∧ ∃ T : σ.Hom π.sm, DenseRange (π.smVal ∘ T) ∧
      ∀ x y, ⟪π.smVal (T x), π.smVal (T y)⟫_ℂ = c.inner x y := by
  let : NormedAddCommGroup σ := InnerProductSpace.Core.toNormedAddCommGroup (cd := c)
  let : InnerProductSpace ℂ σ := ofCore c.toCore
  let e : σ →ₗᵢ[ℂ] Completion σ := Completion.toComplₗᵢ
  have hd : DenseRange e := Completion.denseRange_coe
  have h (g) : ∃ L : Completion σ →ₗᵢ[ℂ] Completion σ, ∀ x, L (e x) = e (σ.ρ g x) :=
    extend_gram e _ (hd.mono Submodule.subset_span) (fun x y => by
      rw [e.inner_map_map, e.inner_map_map]; exact (hc g x y).symm)
  choose L hL using h
  have hone (x) : L 1 x = x :=
    hd.induction_on x (isClosed_eq (L 1).continuous continuous_id) (fun y => by
      rw [hL, ρ_one])
  have hmul (g k x) : L (g*k) x = L g (L k x) :=
    hd.induction_on x (isClosed_eq (L _).continuous ((L g).continuous.comp (L k).continuous))
      (fun y => by rw [hL, hL, hL, ρ_mul])
  have hcont (x) : Continuous (fun g => L g x) := by
    rw [continuous_iff_continuousAt]
    intro g
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    obtain ⟨y, hy⟩ := Metric.mem_closure_range_iff.mp (hd x) _ (half_pos hε)
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (σ.locallyConstant_ρ y) g] with k hk
    have he : L k (e y) = L g (e y) := by rw [hL, hL, hk]
    refine (dist_triangle_right _ _ (L k (e y))).trans_lt ?_
    rw [(L k).dist_map, he, (L g).dist_map]
    exact (add_lt_add hy hy).trans_eq (add_halves ε)
  let π : HilbRep G := {
    V := Completion σ
    ρ := {
      toFun g := (L g).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext hone
      map_mul' g k := ContinuousLinearMap.ext (hmul g k)
    }
    continuous_ρ := hcont
  }
  exact ⟨π, fun g => (L g).norm_map, π.smLift e.toLinearMap (fun g x => (hL g x).symm),
    hd, fun x y => e.inner_map_map x y⟩

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] {σ : SmRep G}

lemma Unitarizable.exists_isIso_sm (hu : σ.Unitarizable) (ha : σ.Admissible) :
    ∃ π : HilbRep G, π.Unitary ∧ σ.IsIso π.sm := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨π, hu, T, hd, h⟩ := σ.exists_hilbRep c hc
  refine ⟨π, hu, (T.ofBijective ⟨?_, π.surjective_of_denseRange_smVal ha T hd⟩).isIso⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply c.definite
  rw [← h, hx, map_zero, inner_zero_left]

lemma Unitarizable.exists_hilbDual (hu : σ.Unitarizable)
    (ha : σ.Admissible) (hi : σ.Irred) :
    ∃ τ : HilbDual G, σ.IsIso τ.rep.sm := by
  obtain ⟨π, hu, h⟩ := hu.exists_isIso_sm ha
  have hi' := π.irred_of_sm (h.irred_iff.mp hi)
  exact ⟨_, h.trans (HilbRep.isIso_rep_mkDual hu hi').sm⟩

end SmRep

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

namespace HilbRep

open Topology.Langlands

variable {π σ : HilbRep G}

private lemma sm_inner_eq_smul (hu : π.Unitary) (hs : σ.Unitary)
    (ha : π.sm.Admissible) (hi : π.sm.Irred) (T : π.sm.Hom σ.sm) :
    ∃ c : ℂ, ∀ x y, ⟪σ.smVal (T x), σ.smVal (T y)⟫_ℂ =
      c * ⟪π.smVal x, π.smVal y⟫_ℂ := by
  let p := π.sm.innerHom (toCore (𝕜 := ℂ) (E := π.smSub))
    (fun g x y => hu.inner g (π.smVal x) (π.smVal y))
  let q := σ.sm.innerHom (toCore (𝕜 := ℂ) (E := σ.smSub))
    (fun g x y => hs.inner g (σ.smVal x) (σ.smVal y))
  have hp : p.Positive := SmRep.positive_innerHom _ _
  have hb := p.bijective_of_injective_flip ha hp.injective hp.flip_injective
  obtain ⟨c, hc⟩ := (hi.conjugate.scalarEnd_of_admissible ha.conjugate).smul_of_bijective hb
    (T.dual.comp (q.comp T.conjugate))
  refine ⟨c, fun x y => ?_⟩
  change π.sm.eval ((T.dual.comp (q.comp T.conjugate)) (π.sm.bar x)) y = _
  rw [hc, SmRep.Hom.smul_apply, map_smul]
  rfl

/-- Automatic boundedness/extension for maps out of an irreducible
admissible unitary representation. -/
lemma exists_extension_sm (hu : π.Unitary) (hs : σ.Unitary)
    (ha : π.sm.Admissible) (hi : π.sm.Irred) (T : π.sm.Hom σ.sm) :
    ∃ L : π →L[ℂ] σ, π.Intertwines σ L ∧ ∀ x, L (π.smVal x) = σ.smVal (T x) := by
  obtain ⟨c, hc⟩ := sm_inner_eq_smul hu hs ha hi T
  let L := (σ.smVal.comp T.toLinearMap).extendOfNorm π.smVal
  have h (x) : L (π.smVal x) = σ.smVal (T x) := by
    refine LinearMap.extendOfNorm_eq π.denseRange_smVal ⟨Real.sqrt ‖c‖, fun y => ?_⟩ x
    have hy := congrArg norm (hc y y)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_mul,
      norm_pow, norm_pow, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_norm, abs_norm] at hy
    change ‖σ.smVal (T y)‖ ≤ _
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hy, mul_pow, Real.sq_sqrt (norm_nonneg c)]
  refine ⟨L, fun g x => π.denseRange_smVal.induction_on x
    (isClosed_eq (L.continuous.comp (π.ρ g).continuous)
      ((σ.ρ g).continuous.comp L.continuous)) (fun y => ?_), h⟩
  rw [← π.smVal_ρ, h, T.comm, σ.smVal_ρ, h]

lemma isIso_of_sm (hu : π.Unitary) (hs : σ.Unitary)
    (ha : π.sm.Admissible) (hi : π.sm.Irred) (e : π.sm.IsIso σ.sm) :
    π.IsIso σ := by
  have hj := e.irred_iff.mp hi
  obtain ⟨e⟩ := e
  obtain ⟨L, hL, h⟩ := exists_extension_sm hu hs ha hi e.toHom
  refine hL.isIso_of_ne_zero hu hs (π.irred_of_sm hi) (σ.irred_of_sm hj) ?_
  rintro rfl
  have := hi.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : π.sm)
  exact hx (e.injective (σ.smVal_injective (by simpa using (h x).symm)))

variable (π)

lemma sm_twist (χ : G →ₜ* ℂˣ) : (π.twist χ).sm.IsIso (π.sm.twist χ) := by
  let i : (π.sm.twist χ).Hom (π.twist χ).sm :=
    (π.twist χ).smLift π.smVal (fun _ _ => rfl)
  refine (i.ofBijective ⟨?_, ?_⟩).isIso.symm
  · intro x y h
    exact π.smVal_injective (congrArg (π.twist χ).smVal h)
  · rintro ⟨x, hx⟩
    have hx' : x ∈ π.smSub := by
      rw [mem_smSub] at hx ⊢
      filter_upwards [hx, eventually_eq_one_char χ] with g hg hg'
      rwa [twist_ρ, hg', Units.val_one, one_smul] at hg
    exact ⟨(⟨x, hx'⟩ : π.smSub), rfl⟩

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
lemma sm_conj : π.conj.sm.IsIso π.sm.conjugate := by
  let e := toDual ℂ π
  let i : π.sm.conjugate.Hom π.conj.sm :=
    π.conj.smLift
      (e.toLinearEquiv.toLinearMap.comp (π.smVal.comp π.sm.unbar.toLinearMap))
      (fun g x => (π.conj_ρ g (π.smVal (π.sm.unbar x))).symm)
  refine (i.ofBijective ⟨?_, ?_⟩).isIso.symm
  · intro x y h
    exact π.sm.unbar.injective (π.smVal_injective (e.injective (congrArg π.conj.smVal h)))
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ∈ π.smSub := by
      rw [mem_smSub] at hy ⊢
      exact hy.mono (fun g hg => e.injective ((π.conj_ρ g x).symm.trans hg))
    exact ⟨π.sm.bar (⟨x, hx⟩ : π.smSub), rfl⟩

lemma exists_sm_dual (ha : π.sm.Admissible) :
    ∃ e : π.dual.sm.Iso π.sm.dual, ∀ l x, π.sm.eval (e l) x = π.dual.smVal l (π.smVal x) := by
  let B : π.dual.sm →ₗ[ℂ] π.sm →ₗ[ℂ] ℂ := {
    toFun l := (π.dual.smVal l).toLinearMap.comp π.smVal
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }
  have h (g l x) : B (π.dual.sm.ρ g l) (π.sm.ρ g x) = B l x := by
    change π.dual.ρ g (π.dual.smVal l) (π.ρ g (π.smVal x)) = _
    rw [dual_ρ_apply, ρ_inv_ρ]
    rfl
  let i := SmRep.Hom.ofPairing _ _ B h
  refine ⟨i.ofBijective (i.bijective_of_injective_flip ha ?_ ?_), fun _ _ => rfl⟩
  · intro l l' hl
    apply π.dual.smVal_injective
    apply ContinuousLinearMap.ext
    intro x
    exact π.denseRange_smVal.induction_on x
      (isClosed_eq (π.dual.smVal l).continuous (π.dual.smVal l').continuous)
      (fun y => congrArg (fun k => π.sm.eval k y) hl)
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply π.smVal_injective
    rw [map_zero]
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun l =>
      π.dual.denseRange_smVal.induction_on l
        (isClosed_eq (ContinuousLinearMap.apply ℂ ℂ (π.smVal x)).continuous continuous_const)
        (fun m => ?_)
    change π.dual.sm.eval (i.flip x) m = 0
    rw [hx, map_zero]
    rfl

lemma sm_dual (ha : π.sm.Admissible) : π.dual.sm.IsIso π.sm.dual :=
  ⟨(π.exists_sm_dual ha).choose⟩

end HilbRep

lemma HilbDual.eq_of_sm {π σ : HilbDual G} (ha : π.rep.sm.Admissible)
    (h : π.rep.sm.IsIso σ.rep.sm) : π = σ :=
  eq_of_isIso (HilbRep.isIso_of_sm π.unitary σ.unitary ha (π.irred.sm ha) h)

end OAI.NumberTheory.Langlands
