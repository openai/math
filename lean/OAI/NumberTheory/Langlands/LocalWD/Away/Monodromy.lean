module

public import OAI.NumberTheory.Langlands.LocalWD.Away.Realizes
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The monodromy argument

An abstract criterion: over p-adic coefficients, if a representation
kills the kernel of a tame parameter near 1, it admits a WD realization.
This includes proving unipotence of suitably deep inertia.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open LieTheory.Langlands

open Module WeilDegree Filter Topology

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

section

open Polynomial

omit [CharZero k] in
/-- A unit conjugate to its qth power is quasiunipotent. -/
theorem quasiunipotent [IsAlgClosed k] {A : Type} [Ring A] [Algebra k A] [Module.Finite k A]
    (σ : A →ₐ[k] A) (q : ℕ) (hq : 1 < q) {x : A} (hx : IsUnit x) (hσ : σ x = x ^ q) :
    ∃ n : ℕ, 0 < n ∧ IsNilpotent (x ^ n - 1) := by
  classical
  let P := minpoly k x
  have hm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hP : aeval x P = 0 := minpoly.aeval ..
  have hd : P ∣ P.comp (X ^ q) := by
    apply minpoly.dvd
    rw [aeval_comp, aeval_X_pow, ← hσ, aeval_algHom_apply, hP, _root_.map_zero]
  have stable (z : k) (hz : z ∈ P.roots) (n : ℕ) : z ^ (q ^ n) ∈ P.roots := by
    induction n with
    | zero => simpa only [pow_zero, pow_one] using hz
    | succ n ih =>
      have e : eval (z ^ (q ^ n)) (P.comp (X ^ q)) = 0 := by
        rw [mem_roots hm.ne_zero, IsRoot.def] at ih
        obtain ⟨_, e⟩ := hd
        rw [e, eval_mul, ih, zero_mul]
      rw [eval_comp, eval_X_pow, ← pow_mul] at e
      exact (mem_roots hm.ne_zero).mpr e
  let S := {z // z ∈ P.roots}
  let f (i : ℕ) (z : S) : S := ⟨z.val ^ (q ^ i), stable _ z.property i⟩
  obtain ⟨i, j, hi, he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
    exact h.lt_or_gt.elim (fun l => ⟨i, j, l, e⟩) (fun l => ⟨j, i, l, e.symm⟩)
  let Q : k[X] := X ^ (q ^ j) - X ^ (q ^ i)
  let N := P.roots.card
  have hQ : P ∣ Q ^ N := by
    have h (z : k) (hz : z ∈ P.roots) : X - C z ∣ Q := by
      unfold Q
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X_pow, eval_X_pow,
        sub_eq_zero]
      exact congrArg Subtype.val (congrFun he.symm ⟨z, hz⟩)
    have hm' := Multiset.prod_dvd_prod_of_dvd (fun z => X - C z) (fun _ => Q) h
    rwa [← (IsAlgClosed.splits P).eq_prod_roots_of_monic hm, Multiset.map_const',
      Multiset.prod_replicate] at hm'
  have hv := _root_.map_dvd (aeval x) hQ
  unfold Q at hv
  rw [hP, zero_dvd_iff, _root_.map_pow, _root_.map_sub, aeval_X_pow, aeval_X_pow] at hv
  have hl : q ^ i < q ^ j := pow_lt_pow_right₀ hq hi
  refine ⟨q ^ j - q ^ i, Nat.sub_pos_of_lt hl, N, ?_⟩
  have hc : Commute (x ^ (q ^ i)) (x ^ (q ^ j - q ^ i) - 1) :=
    (((Commute.refl x).pow_left _).pow_right _).sub_right (Commute.one_right _)
  rw [← ((hx.pow (q ^ i)).pow N).mul_right_eq_zero, ← hc.mul_pow,
    mul_sub, ← pow_add, Nat.add_sub_of_le hl.le, mul_one]
  exact hv

end

variable {c : W → k} (hc : IsParameter c)

include hc

theorem inertia_mul {w : W} (hw : deg w = 0) (v : W) : c (w * v) = c w + c v := by
  rw [hc.mul, normChar_apply, hw, zpow_zero, one_mul]

theorem inertia_pow {w : W} (hw : deg w = 0) (n : ℕ) : c (w ^ n) = n * c w := by
  induction n with
  | zero => rw [pow_zero, hc.one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ', inertia_mul hc hw, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

variable (V : FRep k W) (H : Subgroup W)
  (ho : IsOpen (H : Set W)) (hi : H ≤ inertia W)
  (hk : ∀ w ∈ H, c w = 0 → V.ρ w = 1)

include hi hk

private theorem rho_eq {u v : W} (hu : u ∈ H) (hv : v ∈ H) (he : c u = c v) :
    V.ρ u = V.ρ v := by
  have h := H.div_mem hu hv
  rw [← div_mul_cancel u v] at he ⊢
  rw [inertia_mul hc ((mem_inertia W).mp (hi h)), add_eq_right] at he
  rw [map_mul, hk _ h he, one_mul]

include ho

private theorem exists_test [IsAlgClosed k] :
    ∃ v ∈ H, c v ≠ 0 ∧ IsNilpotent (V.ρ v - 1) := by
  let F := frob W
  have hF : Tendsto (fun w => F * w * F⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (show Continuous (fun w => F * w * F⁻¹) by fun_prop).tendsto 1
  have hn : ∀ᶠ u in 𝓝 1, u ∈ H := ho.mem_nhds H.one_mem
  obtain ⟨u, hcu, hu, hu'⟩ := (hc.frequently.and_eventually (hn.and (hF.eventually hn))).exists
  have du := (mem_inertia W).mp (hi hu)
  let e : V ≃ₗ[k] V := LinearEquiv.ofLinearMap (V.ρ F) (V.ρ F⁻¹)
    (by change V.ρ _ * V.ρ _ = 1; rw [← map_mul, mul_inv_cancel, map_one])
    (by change V.ρ _ * V.ρ _ = 1; rw [← map_mul, inv_mul_cancel, map_one])
  have he : (e.conjAlgEquiv k).toAlgHom (V.ρ u) = V.ρ u ^ q W := by
    calc
      _ = V.ρ (F * u * F⁻¹) := by rw [map_mul, map_mul]; rfl
      _ = V.ρ (u ^ q W) := by
        refine rho_eq hc V H hi hk hu' (H.pow_mem hu _) ?_
        rw [inertia_pow hc du, hc.conj, normChar_apply, deg_frob, zpow_one, mul_comm]
        rw [normChar_apply, du, zpow_zero]
      _ = _ := map_pow ..
  obtain ⟨n, hn, hpow⟩ := quasiunipotent _ _ one_lt_q ((Group.isUnit u).map V.ρ) he
  exact ⟨u ^ n, H.pow_mem hu _,
    by rw [inertia_pow hc du]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hcu,
    by rw [map_pow]; exact hpow⟩

omit hc hi hk ho [TopologicalSpace W] [WeilDegree W] in
/-- Exponential coefficients are continuous. -/
theorem continuous_exp [TopologicalSpace k] [IsTopologicalRing k]
    {N : Module.End k V} (hN : IsNilpotent N) (x : V) (f : V →ₗ[k] k) :
    Continuous (fun a : k => f (endExp (a • N) x)) := by
  let := Module.compHom V (algebraMap ℚ k)
  obtain ⟨n, hn⟩ := hN
  have eqn (a : k) := IsNilpotent.exp_eq_sum (show (a • N) ^ n = 0 by
    rw [smul_pow, hn, smul_zero])
  simp only [endExp_eq, eqn, smul_pow, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_rat_smul, map_smul, Rat.smul_def]
  fun_prop

variable {p : ℕ} [Fact p.Prime]

omit hc hi hk ho in
private theorem padic_nhds {a : ℚ_[p]} (ha : a ≠ 0) {S : Set ℚ_[p]}
    (hs : IsClosed S) (h : ∀ n : ℕ, n * a ∈ S) : S ∈ 𝓝 0 := by
  have h' (x : ℤ_[p]) : (x : ℚ_[p]) * a ∈ S := by
    refine PadicInt.denseRange_natCast.induction_on x
      (hs.preimage (show Continuous (fun x : ℤ_[p] => (x : ℚ_[p]) * a) by fun_prop)) ?_
    simpa
  filter_upwards [Metric.ball_mem_nhds (0 : ℚ_[p]) (norm_pos_iff.mpr ha)] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hxa : ‖x / a‖ ≤ 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr ha)).mpr hx |>.le
  rw [← div_mul_cancel₀ x ha]
  exact h' ⟨_, hxa⟩

variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
  [Algebra ℚ_[p] k]
  (t : W → ℚ_[p]) (ht : Continuous t)
  (hct : ∀ w, algebraMap ℚ_[p] k (t w) = c w)

include ht hct

omit [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] hk in
/-- Near identity we can match the tame parameter using
powers of any inertia element with nonzero parameter. -/
private theorem powers {v : W} (hv : v ∈ H) (hv' : c v ≠ 0) :
    ∀ᶠ w in 𝓝 (1 : W), ∃ u ∈ closure (Set.range (fun n : ℕ => v ^ n)),
      u ∈ H ∧ c w = c u := by
  let S := closure (Set.range (fun n : ℕ => v ^ n))
  have hsub : S ⊆ H :=
    closure_minimal (Set.range_subset_iff.mpr (H.pow_mem hv)) (H.isClosed_of_isOpen ho)
  have hcomp : IsCompact S :=
    (show IsCompact (inertia W : Set W) from compact_ker).of_isClosed_subset
      isClosed_closure (fun _ h => hi (hsub h))
  have t1 : t 1 = 0 := (algebraMap ℚ_[p] k).injective (by rw [hct, hc.one, map_zero])
  have nh : t '' S ∈ 𝓝 (t 1) := by
    rw [t1]
    refine padic_nhds (a := t v) ?_ (hcomp.image ht).isClosed ?_
    · intro e
      exact hv' (by rw [← hct, e, map_zero])
    intro n
    exact ⟨v ^ n, subset_closure ⟨n, rfl⟩, (algebraMap ℚ_[p] k).injective (by
      rw [hct, inertia_pow hc ((mem_inertia W).mp (hi hv)), map_mul, hct, map_natCast])⟩
  filter_upwards [ht.continuousAt nh] with w hw
  obtain ⟨u, hu, e⟩ := hw
  exact ⟨u, hu, hsub hu, by rw [← hct, ← hct, e]⟩

/-- Abstract monodromy construction. -/
theorem monodromy [IsAlgClosed k]
    (hc' : Continuous c) (hV : V.IsContinuous) :
    ∃ D, Realizes c V D := by
  obtain ⟨v, hv, hv', hvρ⟩ := exists_test hc V H ho hi hk
  let := Module.compHom V (algebraMap ℚ k)
  obtain ⟨z, hz, ez⟩ := hvρ.exists_log
  let N := (c v)⁻¹ • z
  have hN : IsNilpotent N := hz.smul _
  have hNv : V.ρ v = endExp (c v • N) := by
    unfold N
    rw [smul_inv_smul₀ hv', endExp_eq, ez]
  have hpow (n : ℕ) : V.ρ (v ^ n) = endExp (c (v ^ n) • N) := by
    induction n with
    | zero => rw [pow_zero, hc.one, zero_smul, endExp_zero, map_one]
    | succ n ih =>
      rw [pow_succ', inertia_mul hc ((mem_inertia W).mp (hi hv)), endExp_add_smul hN,
        map_mul, hNv, ih]
  apply hc.exists_realizes hN
  filter_upwards [ho.mem_nhds H.one_mem, powers hc H ho hi t ht hct hv hv'] with w hw hp
  obtain ⟨u, hu, hu', e⟩ := hp
  rw [rho_eq hc V H hi hk hw hu' e, e]
  ext x
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff k]
  intro f
  rw [map_sub, sub_eq_zero]
  exact closure_minimal (Set.range_subset_iff.mpr (fun n => by
    change f (V.ρ (v ^ n) x) = _
    rw [hpow]
    rfl))
    (isClosed_eq (hV x f) ((continuous_exp V hN x f).comp hc')) hu

end OAI.NumberTheory.Langlands.LocalWD.Away
