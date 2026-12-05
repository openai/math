module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel

namespace OAI

/-!
# Bounds in families for smooth functions on star domains

A small calculus of uniform bounds up to finite order. In particular inversion
of Euler + 1 preserves uniform bounds; see BoundedDerivatives.of_euler.
-/

set_option autoImplicit false

public section

namespace Yamabe.Uhlenbeck.RadialGauge

open Set Filter Topology
open scoped ContDiff

variable
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {I : Type}

/-- Smooth with uniformly bounded derivatives through order n (use on open sets). -/
structure BoundedDerivatives (l : Filter I) (s : Set D) (n : ℕ) (f : I → D → E) : Prop where
  op : IsOpen s
  smooth : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s
  bounds : ∃ C : ℕ → ℝ, ∀ᶠ i in l,
    ∀ x ∈ s, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C k

variable {l : Filter I} {s : Set D} {n : ℕ} {f : I → D → E}

theorem BoundedDerivatives.bound (h : BoundedDerivatives l s n f) {k} (hk : k ≤ n) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C :=
  let ⟨C, hC⟩ := h.bounds
  ⟨C k, hC.mono fun _ hi x hx => hi x hx k hk⟩

theorem BoundedDerivatives.bound_zero (h : BoundedDerivatives l s n f) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ s, ‖f i x‖ ≤ C := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound (Nat.zero_le _)

theorem BoundedDerivatives.of_le (h : BoundedDerivatives l s n f) {m} (hm : m ≤ n) :
    BoundedDerivatives l s m f where
  op := h.op
  smooth := h.smooth
  bounds :=
    let ⟨C, hC⟩ := h.bounds
    ⟨C, hC.mono fun _ hi x hx k hk => hi x hx k (hk.trans hm)⟩

theorem BoundedDerivatives.mk_zero (hs : IsOpen s)
    (hd : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s)
    (hb : ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ s, ‖f i x‖ ≤ C) :
    BoundedDerivatives l s 0 f where
  op := hs
  smooth := hd
  bounds := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨fun _ => C, hC.mono ?_⟩
    intro i hi x hx k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa only [norm_iteratedFDeriv_zero] using hi x hx

theorem BoundedDerivatives.of_deriv (h : BoundedDerivatives l s 0 f)
    (hd : BoundedDerivatives l s n fun i => fderiv ℝ (f i)) :
    BoundedDerivatives l s (n + 1) f where
  op := h.op
  smooth := h.smooth
  bounds := by
    obtain ⟨C, hC⟩ := h.bounds
    obtain ⟨K, hK⟩ := hd.bounds
    refine ⟨fun k => Nat.casesOn (motive := fun _ => ℝ) k (C 0) K, ?_⟩
    filter_upwards [hC, hK] with i hCi hKi x hx k hk
    cases k with
    | zero => exact hCi x hx 0 le_rfl
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact hKi x hx k (Nat.le_of_succ_le_succ hk)

private theorem BoundedDerivatives.deriv (h : BoundedDerivatives l s (n + 1) f) :
    BoundedDerivatives l s n fun i => fderiv ℝ (f i) where
  op := h.op
  smooth := h.smooth.mono fun _ hi => hi.fderiv_of_isOpen h.op (by simp)
  bounds := by
    obtain ⟨C, hC⟩ := h.bounds
    refine ⟨fun k => C (k+1), hC.mono ?_⟩
    intro i hi x hx k hk
    rw [norm_iteratedFDeriv_fderiv]
    exact hi x hx (k+1) (Nat.succ_le_succ hk)

theorem BoundedDerivatives.congr (h : BoundedDerivatives l s n f) {g : I → D → E}
    (he : ∀ᶠ i in l, ∀ x ∈ s, g i x = f i x) : BoundedDerivatives l s n g where
  op := h.op
  smooth := h.smooth.mp <| he.mono fun _ hi hdi => hdi.congr hi
  bounds := by
    obtain ⟨C, hC⟩ := h.bounds
    refine ⟨C, ?_⟩
    filter_upwards [he, hC] with i hei hCi x hx k hk
    rw [← iteratedFDerivWithin_of_isOpen _ h.op hx, iteratedFDerivWithin_congr
      (show EqOn (g i) (f i) s from fun {_} => hei _) hx,
      iteratedFDerivWithin_of_isOpen _ h.op hx]
    exact hCi x hx k hk

theorem BoundedDerivatives.const (hs : IsOpen s) (a : E) : BoundedDerivatives l s n fun _ _ => a where
  op := hs
  smooth := Eventually.of_forall fun _ => contDiffOn_const
  bounds := by
    refine ⟨fun _ => ‖a‖, Eventually.of_forall ?_⟩
    intro i x _ k _
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_succ_const]

theorem BoundedDerivatives.id (hs : IsOpen s) (hb : Bornology.IsBounded s) :
    BoundedDerivatives l s n fun _ x => x := by
  obtain ⟨K, hK⟩ := hb.exists_norm_le
  have h : BoundedDerivatives l s 0 fun _ x => x := .mk_zero hs
    (Eventually.of_forall fun _ => contDiffOn_id) ⟨K, Eventually.of_forall fun _ => hK⟩
  cases n with
  | zero => exact h
  | succ n =>
    apply h.of_deriv
    exact (.congr (.const hs (.id ℝ D)) (Eventually.of_forall fun _ _ _ => fderiv_id))

private theorem leinf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))

theorem BoundedDerivatives.linear (h : BoundedDerivatives l s n f) (L : E →L[ℝ] F) :
    BoundedDerivatives l s n fun i x => L (f i x) where
  op := h.op
  smooth := h.smooth.mono fun _ hi => L.contDiff.comp_contDiffOn hi
  bounds := by
    obtain ⟨C, hC⟩ := h.bounds
    refine ⟨fun k => ‖L‖ * C k, ?_⟩
    filter_upwards [h.smooth, hC] with i hd hb x hx k hk
    exact (L.norm_iteratedFDeriv_comp_left (hd.contDiffAt (h.op.mem_nhds hx))
      (leinf k)).trans (mul_le_mul_of_nonneg_left (hb x hx k hk) (norm_nonneg _))

private theorem BoundedDerivatives.add (h : BoundedDerivatives l s n f) {g : I → D → E}
    (h' : BoundedDerivatives l s n g) :
    BoundedDerivatives l s n fun i x => f i x + g i x where
  op := h.op
  smooth := (h.smooth.and h'.smooth).mono fun _ hi => hi.1.add hi.2
  bounds := by
    obtain ⟨C, hC⟩ := h.bounds
    obtain ⟨K, hK⟩ := h'.bounds
    refine ⟨fun k => C k + K k, ?_⟩
    filter_upwards [h.smooth, h'.smooth, hC, hK] with i df dg cf cg x hx k hk
    rw [fun_iteratedFDeriv_add_apply
      ((df.contDiffAt (h.op.mem_nhds hx)).of_le (leinf k))
      ((dg.contDiffAt (h.op.mem_nhds hx)).of_le (leinf k))]
    exact (norm_add_le _ _).trans (add_le_add (cf x hx k hk) (cg x hx k hk))

theorem BoundedDerivatives.sub (h : BoundedDerivatives l s n f) {g : I → D → E}
    (h' : BoundedDerivatives l s n g) :
    BoundedDerivatives l s n fun i x => f i x - g i x := by
  simp only [sub_eq_add_neg]
  exact h.add (h'.linear (-.id ℝ E))

theorem BoundedDerivatives.bilinear (h : BoundedDerivatives l s n f) {g : I → D → F}
    (h' : BoundedDerivatives l s n g)
    (B : E →L[ℝ] F →L[ℝ] G) :
    BoundedDerivatives l s n fun i x => B (f i x) (g i x) where
  op := h.op
  smooth := (h.smooth.and h'.smooth).mono fun _ hi =>
    (B.contDiff.comp_contDiffOn hi.1).clm_apply hi.2
  bounds := by
    obtain ⟨C, hC⟩ := h.bounds
    obtain ⟨K, hK⟩ := h'.bounds
    refine ⟨fun k => ‖B‖ * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * C j * K (k-j), ?_⟩
    filter_upwards [h.smooth, h'.smooth, hC, hK] with i df dg cf cg x hx k hk
    rw [← iteratedFDerivWithin_of_isOpen _ h.op hx]
    refine (B.norm_iteratedFDerivWithin_le_of_bilinear df dg h.op.uniqueDiffOn hx
      (leinf k)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (norm_nonneg B))
    intro j hj
    rw [iteratedFDerivWithin_of_isOpen _ h.op hx, iteratedFDerivWithin_of_isOpen _ h.op hx]
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfj := cf x hx j (hjk.trans hk)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hfj (by positivity))
      (cg x hx _ ((Nat.sub_le ..).trans hk)) (norm_nonneg _)
      (mul_nonneg (by positivity) ((norm_nonneg _).trans hfj))

theorem BoundedDerivatives.sum {J : Type} (hs : IsOpen s) (t : Finset J) {v : J → I → D → E}
    (h : ∀ j, BoundedDerivatives l s n (v j)) :
    BoundedDerivatives l s n fun i x => ∑ j ∈ t, v j i x := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact .const hs _
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih

theorem BoundedDerivatives.of_apply [FiniteDimensional ℝ E] {J : Type} [Fintype J] (hs : IsOpen s)
    (b : Module.Basis J ℝ E) {a : I → D → E →L[ℝ] F}
    (h : ∀ j, BoundedDerivatives l s n fun i x => a i x (b j)) :
    BoundedDerivatives l s n a := by
  let L (j : J) := ContinuousLinearMap.smulRightL ℝ E F
    (b.coord j).toContinuousLinearMap
  refine (BoundedDerivatives.sum hs .univ (fun j => (h j).linear (L j))).congr ?_
  refine Eventually.of_forall fun i x _ => ContinuousLinearMap.ext fun y => ?_
  rw [sum_apply]
  change _ = ∑ j, (b.repr y) j • a i x (b j)
  simp_rw [← map_smul, ← map_sum, b.sum_repr]

/-! ## Inverting the Euler operator -/

private noncomputable def euler (c : D) (m : ℕ) (v : D → E) (x : D) : E :=
  fderiv ℝ v x (x - c) + (↑(m+1) : ℝ) • v x

variable {c : D} {m : ℕ}

private theorem euler_bound (hs : IsOpen s) (hsc : StarConvex ℝ c s)
    {v : D → E} (hv : ContDiffOn ℝ ∞ v s)
    {C : ℝ} (h : ∀ x ∈ s, ‖euler c m v x‖ ≤ C)
    {x} (hx : x ∈ s) :
    ‖v x‖ ≤ C := by
  let p (t : ℝ) := c + t • (x - c)
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ s :=
    fun t ht => hsc.add_smul_sub_mem hx ht.1 ht.2
  let z (t : ℝ) := t ^ (m+1) • v (p t)
  let z' (t : ℝ) := t ^ m • euler c m v (p t)
  suffices ‖z 1 - z 0‖ ≤ C by simpa [z, p] using this
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := z')
  · intro t ht
    apply HasDerivAt.hasDerivWithinAt
    have dp : HasDerivAt p (x - c) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x - c)).const_add c
    have dv := ((hv.contDiffAt (hs.mem_nhds (hp t ht))).differentiableAt
      (by simp)).hasFDerivAt
    dsimp only [z', euler]
    rw [show p t - c = t • (x - c) by simp [p], map_smul, smul_add,
      smul_smul, smul_smul, ← pow_succ, mul_comm (t^m)]
    exact (hasDerivAt_pow (m+1) t).smul (dv.comp_hasDerivAt t dp)
  · intro t ht
    dsimp only [z']
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2.le)).trans
      (h _ (hp t (Ico_subset_Icc_self ht)))

private theorem euler_deriv {v : D → E} {x}
    (hv : ContDiffAt ℝ ∞ v x) :
    euler c (m + 1) (fderiv ℝ v) x = fderiv ℝ (euler c m v) x := by
  have dv := (hv.differentiableAt (by simp)).hasFDerivAt
  have ddv := ((hv.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt
  have sym := hv.isSymmSndFDerivAt (by simp)
  have dx : HasFDerivAt (fun y => y - c) (.id ℝ D) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const c
  refine Eq.trans ?_ ((ddv.clm_apply dx).add (dv.const_smul (↑(m+1) : ℝ))).fderiv.symm
  apply ContinuousLinearMap.ext
  intro z
  simp only [euler, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  rw [sym (x - c) z, Nat.cast_add (m+1), Nat.cast_one, add_smul, one_smul]
  abel

private theorem of_euler_zero (hsc : StarConvex ℝ c s)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s)
    (h : BoundedDerivatives l s n fun i => euler c m (f i)) :
    BoundedDerivatives l s 0 f := by
  obtain ⟨C, hC⟩ := h.bound_zero
  refine .mk_zero h.op hf ⟨C, ?_⟩
  filter_upwards [hf, hC] with i hfi hCi x hx
  exact euler_bound h.op hsc hfi hCi hx

private theorem of_euler (hsc : StarConvex ℝ c s)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s)
    (h : BoundedDerivatives l s n fun i => euler c m (f i)) :
    BoundedDerivatives l s n f := by
  induction n generalizing E m with
  | zero => exact of_euler_zero hsc hf h
  | succ n ih =>
    apply (of_euler_zero hsc hf h).of_deriv
    apply ih (m := m + 1) (hf.mono fun _ hi => hi.fderiv_of_isOpen h.op (by simp))
    exact h.deriv.congr (hf.mono fun _ hi _ hx => euler_deriv (hi.contDiffAt (h.op.mem_nhds hx)))

/-- Inversion of Euler+1 preserves uniform bounds up to order n. -/
theorem BoundedDerivatives.of_euler (hsc : StarConvex ℝ c s)
    (hf : ∀ᶠ i in l, ContDiffOn ℝ ∞ (f i) s)
    (h : BoundedDerivatives l s n fun i x => fderiv ℝ (f i) x (x - c) + f i x) :
    BoundedDerivatives l s n f := by
  apply Yamabe.Uhlenbeck.RadialGauge.of_euler (m := 0) hsc hf
  exact h.congr (Eventually.of_forall fun _ _ _ => by simp [euler])

end Yamabe.Uhlenbeck.RadialGauge

end

end OAI
