module

public import OAI.NumberTheory.Langlands.AwayIndependence
public import OAI.NumberTheory.Langlands.FRep.Unramified
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Inertia invariants and coinvariants of Deligne realizations
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open LieTheory.Langlands

open WeilDegree Module Filter Topology LocalWeil

variable {k : Type} [Field k] [CharZero k]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem lift (g : AbsGal K) (hg : g ∈ AbsGal.inertia K) :
    ∃ w ∈ inertia (LocalWeil K), toGalois K w = g := by
  obtain ⟨w, hw, h⟩ := exists_lift_na g 0 (by
    rw [(AbsGal.mem_inertia _ _).mp hg, Int.cast_zero]; rfl)
  exact ⟨w, h, hw⟩

variable {X : FRep k (AbsGal K)} {D : WD k (LocalWeil K)} {c : LocalWeil K → k}
  (hc : IsParameter c) (e : D ≃ₗ[k] X)
  (he : ∀ w x, X.ρ (toGalois K w) (e x) = e (endExp (c w • D.N) (D.r.ρ w x)))

include hc in
private theorem small (D : WD k (LocalWeil K)) :
    ∃ᶠ w in 𝓝 (1 : LocalWeil K), c w ≠ 0 ∧ w ∈ inertia (LocalWeil K) ∧ D.r.ρ w = 1 :=
  hc.frequently.and_eventually (((isOpen_inertia _).eventually_mem (inertia _).one_mem).and
    D.openKer.eventually)

include he in
private theorem on_ker (w : LocalWeil K) (x : D) (hx : D.N x = 0) :
    X.ρ (toGalois K w) (e x) = e (D.r.ρ w x) := by
  have hr : D.N (D.r.ρ w x) = 0 := D.kerSub.apply_mem_toSubmodule w hx
  rw [he, e.injective.eq_iff, endExp_apply_eq_self (D.nilpotent.smul _),
    LinearMap.smul_apply, hr, smul_zero]

include he hc in
private theorem invariant (x : D) :
    e x ∈ X.fixedSubmodule (AbsGal.inertia K) ↔
    D.N x = 0 ∧ ∀ w ∈ inertia (LocalWeil K), D.r.ρ w x = x := by
  rw [FRep.mem_fixedSubmodule]
  constructor
  · intro h
    have hx : D.N x = 0 := by
      obtain ⟨w, hw, hi, hr⟩ := (small hc D).exists
      specialize h _ ((LocalWeil.mem_inertia w).mp hi)
      rwa [he, e.injective.eq_iff, hr, End.one_apply, endExp_apply_eq_self (D.nilpotent.smul _),
        LinearMap.smul_apply, smul_eq_zero_iff_right hw] at h
    refine ⟨hx, fun w hw => e.injective ?_⟩
    rw [← on_ker e he _ _ hx]
    exact h _ ((LocalWeil.mem_inertia w).mp hw)
  · rintro ⟨hx, hh⟩ g hg
    obtain ⟨w, hw, rfl⟩ := lift g hg
    rw [on_ker e he _ _ hx, hh w hw]

include hc

variable (h : Realizes c (X.comp (toGalois K).toMonoidHom) D)

include h

theorem Realizes.eulerPart :
    D.eulerPart.Iso ((X.fixed (AbsGal.inertia K)).comp (toGalois K).toMonoidHom) := by
  obtain ⟨e : D ≃ₗ[k] X, he⟩ := h
  let f : D.eulerPart →ₗ[k] X.fixed (AbsGal.inertia K) := {
    toFun x := ⟨e x.1.1, (invariant hc e he _).mpr ⟨x.1.2, fun w hw =>
      congrArg Subtype.val (x.2 ⟨w, hw⟩)⟩⟩
    map_add' x y := Subtype.ext (map_add e x.1.1 y.1.1)
    map_smul' a x := Subtype.ext (map_smul e a x.1.1)
  }
  have hf : Function.Bijective f := by
    constructor
    · exact fun x y hy => Subtype.ext (Subtype.ext (e.injective (congrArg Subtype.val hy)))
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨hN, hr⟩ := (invariant hc e he x).mp hx
      exact ⟨⟨⟨x, hN⟩, fun w => Subtype.ext (hr w w.property)⟩, rfl⟩
  refine ⟨.mk (.ofBijective f hf) fun w => LinearMap.ext fun x => ?_⟩
  exact Subtype.ext (on_ker e he w x.1.1 x.1.2).symm

theorem Realizes.unramified : D.Unramified ↔ X.Unramified := by
  obtain ⟨e : D ≃ₗ[k] X, he⟩ := h
  constructor
  · rintro ⟨hn, hr⟩ g hg
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨w, hw, rfl⟩ := lift g hg
    rw [on_ker e he _ x (by rw [hn]; rfl), show D.r.ρ w = 1 from hr hw, End.one_apply,
        End.one_apply]
  · intro hu
    have aux (x : D) := (invariant hc e he x).mp (fun g => by rw [hu _ g.property]; rfl)
    exact ⟨LinearMap.ext (fun x => (aux x).1),
      fun w hw => show D.r.ρ w = 1 from LinearMap.ext fun x => (aux x).2 w hw⟩

theorem Realizes.N_zero :
    D.N = 0 ↔ (X.ρ '' (AbsGal.inertia K : Set (AbsGal K))).Finite := by
  constructor
  · intro hN
    have hok := (h.of_zero hN).openKer.mp D.openKer
    apply (hok.finite_image (compact_ker (W := LocalWeil K))).subset
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨w, hw, rfl⟩ := lift g hg
    exact ⟨w, hw, rfl⟩
  · intro hf
    obtain ⟨e : D ≃ₗ[k] X, he⟩ := h
    change ∀ w x, X.ρ (toGalois K w) (e x) = _ at he
    obtain ⟨w, hw, hi, hr⟩ := (small hc D).exists
    let g := toGalois K w
    have hp (n : ℕ) (x : D) :
        X.ρ (g ^ n) (e x) = e (endExp ((n * c w) • D.N) x) := by
      induction n with
      | zero => rw [pow_zero, map_one, Nat.cast_zero, zero_mul, zero_smul, endExp_zero]; rfl
      | succ n ih =>
        rw [pow_succ', map_mul, End.mul_apply, ih, he, hr, End.one_apply,
          exp_smul_add D.nilpotent, Nat.cast_succ, add_mul, one_mul, add_comm (c w)]
    have := hf.to_subtype
    let f (n : ℕ) : X.ρ '' (AbsGal.inertia K : Set (AbsGal K)) :=
      ⟨_, g ^ n, (AbsGal.inertia K).pow_mem ((LocalWeil.mem_inertia w).mp hi) n, rfl⟩
    obtain ⟨n, m, hne, eq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have h' : (n * c w) • D.N = (m * c w) • D.N := by
      apply endExp_inj (D.nilpotent.smul _) (D.nilpotent.smul _)
      ext x
      apply e.injective
      rw [← hp, ← hp, show X.ρ (g ^ n) = X.ρ (g ^ m) from congrArg Subtype.val eq]
    by_contra hn
    exact hne (Nat.cast_injective (mul_right_cancel₀ hw (smul_left_injective k hn h')))

omit h hc

private theorem proj_exp (D : WD k (LocalWeil K)) (a : k) (x : D) :
    D.coinvProjection (endExp (a • D.N) x) = D.coinvProjection x := by
  have hh := commute_exp_smul D.nilpotent IsNilpotent.zero D.coinvProjection.toLinearMap 1
    (fun y => by
      rw [one_smul, LinearMap.zero_apply]
      exact (D.coinvProjection_eq_zero _).mpr ⟨y, rfl⟩) a x
  rw [smul_zero, endExp_zero] at hh
  exact hh

private theorem range_exp (D : WD k (LocalWeil K)) {a : k} (ha : a ≠ 0) :
    LinearMap.range (endExp (a • D.N) - 1) = LinearMap.range D.N := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, rfl⟩
    rw [← D.coinvProjection_eq_zero, LinearMap.sub_apply, map_sub, proj_exp, End.one_apply,
      sub_self]
  · have hk : LinearMap.ker (endExp (a • D.N) - 1) = LinearMap.ker D.N := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
        End.one_apply, endExp_apply_eq_self (D.nilpotent.smul _), LinearMap.smul_apply,
        smul_eq_zero_iff_right ha]
    have hh := LinearMap.finrank_range_add_finrank_ker (endExp (a • D.N) - 1)
    rw [hk] at hh
    exact Nat.add_right_cancel (hh.trans (LinearMap.finrank_range_add_finrank_ker D.N).symm)

private theorem open_sub (D : WD k (LocalWeil K)) :
    ∃ H : OpenSubgroup (AbsGal K), ∀ w ∈ inertia (LocalWeil K),
      toGalois K w ∈ H → D.r.ρ w = 1 := by
  let S := (inertia (LocalWeil K) : Set (LocalWeil K)) \ (D.r.ρ.ker : Set (LocalWeil K))
  have hS : IsCompact S := compact_ker.diff D.openKer
  have ho := (hS.image (toGalois K).continuous).isClosed.isOpen_compl
  have hn : (1 : AbsGal K) ∈ (toGalois K '' S)ᶜ := by
    rintro ⟨w, hw, eq⟩
    have : w = 1 := injective_toGalois K (eq.trans (map_one _).symm)
    exact hw.2 (this.symm ▸ D.r.ρ.ker.one_mem)
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K _ _).mp (ho.mem_nhds hn)
  refine ⟨⟨_, E.fixingSubgroup_isOpen⟩, fun w hw hh => ?_⟩
  by_contra h'
  exact hE hh ⟨w, ⟨hw, h'⟩, rfl⟩

include hc h

theorem Realizes.coinv :
    ∃ π : X →ₗ[k] D.coinv, Function.Surjective π ∧
      (∀ w x, π (X.ρ (toGalois K w) x) = D.coinv.ρ w (π x)) ∧
      ∃ H₀ : OpenSubgroup (AbsGal K), ∀ H : OpenSubgroup (AbsGal K), H ≤ H₀ →
        LinearMap.ker π = Submodule.span k {y | ∃ g ∈ H, g ∈ AbsGal.inertia K ∧
          ∃ x, y = X.ρ g x - x} := by
  obtain ⟨e : D ≃ₗ[k] X, he⟩ := h
  change ∀ w x, X.ρ (toGalois K w) (e x) = _ at he
  obtain ⟨H₀, h₀⟩ := open_sub D
  let π := D.coinvProjection.toLinearMap ∘ₗ e.symm.toLinearMap
  have hp (x) : π (e x) = D.coinvProjection x :=
    congrArg D.coinvProjection (e.symm_apply_apply x)
  refine ⟨π, D.coinvProjection_surjective.comp e.symm.surjective, ?_, H₀, fun H hH => ?_⟩
  · intro w y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [he, hp, hp, proj_exp]
    exact DFunLike.congr_fun (D.coinvProjection.isIntertwining' w) x
  apply le_antisymm
  · have ev : ∀ᶠ w in 𝓝 (1 : LocalWeil K), toGalois K w ∈ H :=
      (show Continuous (toGalois K) from (toGalois K).continuous).continuousAt
        (H.isOpen.mem_nhds (by rw [map_one]; exact H.one_mem))
    obtain ⟨w, ⟨hw, hi, hr⟩, hh⟩ := ((small hc D).and_eventually ev).exists
    intro y hy
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [LinearMap.mem_ker, hp, D.coinvProjection_eq_zero, ← range_exp D hw] at hy
    obtain ⟨x, rfl⟩ := hy
    refine Submodule.subset_span ⟨_, hh, (LocalWeil.mem_inertia w).mp hi, e x, ?_⟩
    rw [he, hr, End.one_apply, LinearMap.sub_apply, map_sub, End.one_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, gi, x, rfl⟩
    obtain ⟨w, wi, rfl⟩ := lift g gi
    obtain ⟨x, rfl⟩ := e.surjective x
    change π _ = 0
    rw [he, map_sub, hp, hp, proj_exp, h₀ w wi (hH hg), End.one_apply, sub_self]

end OAI.NumberTheory.Langlands.LocalWD.Away
