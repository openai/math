module

public import OAI.NumberTheory.Langlands.LieArea
public import OAI.NumberTheory.Langlands.LieAlg.LieTangent
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A piecewise smooth slice

We construct an equivariant map for right translation by a closed subgroup,
piecewise smooth with differentials projecting onto its Lie algebra.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace OAI.NumberTheory.Langlands.LieAlg

open Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Adjoint action as a CLM. -/
@[expose] public def AdCLM (g : G) :=
  (Ad g).toLinearEquiv.toLinearMap.toContinuousLinearMap

public lemma AdCLM_apply (g : G) (x : LieAlg G) : AdCLM g x = Ad g x := rfl

variable [IsMatrixLie G]

namespace HasLeftDeriv

variable {F R : G → G} {g : G} {L M : LieAlg G →L[ℝ] LieAlg G}

omit [IsMatrixLie G] in
private lemma tendsto_zero {u : LieAlg G → LieAlg G} (hu : HasStrictFDerivAt u L 0)
    (h : u 0 = 0) : Tendsto u (𝓝 0) (𝓝 0) := by
  simpa [h] using hu.continuousAt.tendsto

private lemma frame (g : G) : Tendsto (fun z ↦ g * exp z) (𝓝 0) (𝓝 g) := by
  simpa using tendsto_exp_zero.const_mul g

public lemma congr (h : HasLeftDeriv F g L) (e : R =ᶠ[𝓝 g] F) : HasLeftDeriv R g L := by
  obtain ⟨u, u0, du, eu⟩ := h
  refine ⟨u, u0, du, ?_⟩
  filter_upwards [eu, (frame g).eventually e] with z ez ez'
  rw [ez', ez, e.self_of_nhds]

omit [IsMatrixLie G] in
public lemma comp (h : HasLeftDeriv R (F g) M) (h' : HasLeftDeriv F g L) :
    HasLeftDeriv (R ∘ F) g (M.comp L) := by
  obtain ⟨u, u0, du, eu⟩ := h'
  obtain ⟨v, v0, dv, ev⟩ := h
  refine ⟨v ∘ u, by simp [u0, v0], HasStrictFDerivAt.comp (f := u) _ (by rwa [u0]) du, ?_⟩
  filter_upwards [eu, (tendsto_zero du u0).eventually ev] with z ez ez'
  rw [Function.comp_apply, ez, ez']
  rfl

public lemma const (g c : G) : HasLeftDeriv (fun _ ↦ c) g 0 :=
  ⟨_, rfl, hasStrictFDerivAt_const 0 _, by simp⟩

omit [IsMatrixLie G] in
public lemma self (g : G) : HasLeftDeriv (fun x ↦ x) g 1 :=
  ⟨_, rfl, hasStrictFDerivAt_id _, .of_forall fun _ ↦ rfl⟩

public lemma inv_self (g : G) : HasLeftDeriv (fun x ↦ x⁻¹) g (-AdCLM g) :=
  ⟨_, map_zero _, (-AdCLM g).hasStrictFDerivAt, by
    simp [AdCLM_apply, exp_Ad, mul_assoc]⟩

public lemma mul (h : HasLeftDeriv F g L) (h' : HasLeftDeriv R g M) :
    HasLeftDeriv (fun x ↦ F x * R x) g ((AdCLM (R g)⁻¹).comp L + M) := by
  obtain ⟨u, u0, du, eu⟩ := h
  obtain ⟨v, v0, dv, ev⟩ := h'
  let A := AdCLM (R g)⁻¹
  let w := fun z ↦ exp (A (u z)) * exp (v z)
  have d := (A.hasStrictFDerivAt.comp _ du)
  refine ⟨fun z ↦ log (w z), by simp [w, u0, v0], ?_, ?_⟩
  · have b := (contDiffAt_bch (G := G)).hasStrictFDerivAt' hasFDerivAt_bch (by simp)
    have : ((A ∘ u) 0, v 0) = 0 := by simp [u0, v0]
    rw [← this] at b
    exact b.comp (f := fun z ↦ (A (u z), v z)) 0 (d.prodMk dv)
  have ht : Tendsto w (𝓝 0) (𝓝 1) := by
    simpa using (tendsto_exp_zero.comp (tendsto_zero d (by simp [u0]))).mul
      (tendsto_exp_zero.comp (tendsto_zero dv v0))
  filter_upwards [eu, ev, ht.eventually eventually_exp_log] with z ez ez' ew
  rw [ez, ez', ew]
  simp [w, A, AdCLM_apply, exp_Ad, mul_assoc]

private lemma log_expr (h : HasLeftDeriv F g L) :
    HasFDerivAt (fun z ↦ log ((F g)⁻¹ * F (g * exp z))) L 0 := by
  obtain ⟨u, u0, du, eu⟩ := h
  apply du.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [eu, (tendsto_zero du u0).eventually eventually_log_exp] with z ez el
  rw [ez, inv_mul_cancel_left, el]

end HasLeftDeriv

variable (K : Subgroup G) [IsClosed (K : Set G)]

public lemma eventually_log_mem : ∀ᶠ g in 𝓝 (1 : G), g ∈ K → log g ∈ tangent K := by
  have : ∀ᶠ g in 𝓝 (1 : K), log g.val ∈ tangent K := by
    filter_upwards [eventually_log_map K.subtypeₜ] with g e
    exact ⟨_, e.symm⟩
  rw [nhds_subtype, eventually_comap] at this
  filter_upwards [this] with g h hg
  exact h ⟨g, hg⟩ rfl

omit [IsClosed (K : Set G)] in
@[expose] public def RetractsTangent (L : LieAlg G →L[ℝ] LieAlg G) : Prop :=
  (∀ x, L x ∈ tangent K) ∧ ∀ x ∈ tangent K, L x = x

public lemma HasLeftDeriv.retracts {F : G → G} {g L} (h : HasLeftDeriv F g L)
    (hm : ∀ a, F a ∈ K) (he : ∀ k ∈ K, F (g * k) = F g * k) :
    RetractsTangent K L := by
  constructor
  · let P := (tangent K).toSubmodule.starProjection
    have ht : Tendsto (fun z ↦ (F g)⁻¹ * F (g * exp z)) (𝓝 0) (𝓝 1) := by
      simpa using (h.continuousAt.tendsto.comp (frame g)).const_mul (F g)⁻¹
    have e : L = P.comp L := by
      apply h.log_expr.unique
      apply (P.hasFDerivAt.comp _ h.log_expr).congr_of_eventuallyEq
      filter_upwards [ht.eventually (eventually_log_mem K)] with z hz
      symm
      exact Submodule.starProjection_eq_self_iff.mpr
        (hz (K.mul_mem (K.inv_mem (hm _)) (hm _)))
    rw [e]
    exact fun x ↦ (tangent K).toSubmodule.starProjection_apply_mem _
  · let i := (tangent K).toSubmodule.subtypeL
    have d := h.log_expr
    rw [← map_zero i] at d
    have t : Tendsto i (𝓝 0) (𝓝 0) := by simpa using i.continuous.tendsto 0
    have e : L.comp i = i := by
      symm
      apply (i.hasFDerivAt (x := 0)).unique
      apply (d.comp 0 i.hasFDerivAt).congr_of_eventuallyEq
      filter_upwards [t.eventually eventually_log_exp] with x hx
      rw [Function.comp_apply, he (exp (i x)) (exp_mem x.property), inv_mul_cancel_left, hx]
    exact fun x hx ↦ DFunLike.congr_fun e ⟨x, hx⟩

namespace Slice

private def psi (P : LieAlg G →L[ℝ] LieAlg G) (x : LieAlg G) :=
  exp (x - P x) * exp (P x)

private lemma factorization (P : LieAlg G →L[ℝ] LieAlg G) :
    ∃ f : LieAlg G → LieAlg G,
      ContDiffAt ℝ ω f 0 ∧ f 0 = 0 ∧
      (∀ᶠ g in 𝓝 1, psi P (f (log g)) = g) ∧
      (∀ᶠ x in 𝓝 0, f (log (psi P x)) = x) := by
  let Q := (1 - P).prod P
  let d := log ∘ psi P
  have p0 : psi P 0 = 1 := by simp [psi]
  have d0 : d 0 = 0 := by simp [d, p0]
  have hc : ContDiffAt ℝ ω d 0 := by
    have h := contDiffAt_bch (G := G)
    rw [← map_zero Q] at h
    exact h.comp 0 Q.contDiff.contDiffAt
  let e := ContinuousLinearEquiv.refl ℝ (LieAlg G)
  have hd : HasFDerivAt d (e : _ →L[ℝ] _) 0 := by
    have h := hasFDerivAt_bch (G := G)
    rw [← map_zero Q] at h
    convert! h.comp 0 Q.hasFDerivAt using 1
    ext x
    exact (sub_add_cancel x (P x)).symm
  have hs := hc.hasStrictFDerivAt' hd (by simp)
  let f := hs.localInverse d e 0
  have cf : ContDiffAt ℝ ω f 0 := by
    rw [← d0]
    exact hc.to_localInverse hd (by simp)
  have l : ∀ᶠ x in 𝓝 0, f (d x) = x := hs.eventually_left_inverse
  have r : ∀ᶠ x in 𝓝 0, d (f x) = x := d0 ▸ hs.eventually_right_inverse
  have f0 : f 0 = 0 := by simpa [d0] using l.self_of_nhds
  have cp : Continuous (psi P) :=
    (continuous_exp.comp (continuous_id.sub P.continuous)).mul (continuous_exp.comp P.continuous)
  have ht : Tendsto (psi P ∘ f) (𝓝 0) (𝓝 1) := by
    simpa [f0, p0] using (cp.tendsto _).comp cf.continuousAt
  refine ⟨f, cf, f0, ?_, l⟩
  filter_upwards [tendsto_log.eventually r, eventually_exp_log,
    (ht.comp tendsto_log).eventually eventually_exp_log] with g hr hg he
  exact he.symm.trans ((congrArg exp hr).trans hg)

/-- Analytic expressions in exponential coordinates give left derivatives. -/
private lemma coord {u : LieAlg G → LieAlg G} (hu : ContDiffAt ℝ ω u 0) :
    ∀ᶠ g in 𝓝 (1 : G), ∃ L, HasLeftDeriv (exp ∘ u ∘ log) g L := by
  obtain ⟨U, H⟩ := exists_expDomain G
  filter_upwards [tendsto_log.eventually (hu.eventually (by simp)),
    tendsto_log.eventually (H.isOpen.mem_nhds H.zero_mem), eventually_exp_log]
    with g hg hgU he
  let a := u (log g)
  let v := fun z ↦ u (log (g * exp z))
  have v0 : v 0 = a := by simp [v, a]
  have cv : ContDiffAt ℝ ω v 0 := by
    have d := H.lift _ hgU
    rw [he] at d
    exact ContDiffAt.comp _ (by simpa) d
  let w := fun z ↦ (exp a)⁻¹ * exp (v z)
  have k : ContDiffAt ℝ ω (fun y ↦ log ((exp a)⁻¹ * exp y)) (v 0) := by
    rw [v0]
    exact contDiffAt_bch_left a
  have d : ContDiffAt ℝ ω (log ∘ w) 0 := k.comp _ cv
  have t : Tendsto w (𝓝 0) (𝓝 1) := by
    simpa [v0] using ((continuous_exp.tendsto _).comp cv.continuousAt).const_mul (exp a)⁻¹
  refine ⟨_, _, by simp [w, v0], d.hasStrictFDerivAt (by simp), ?_⟩
  filter_upwards [t.eventually eventually_exp_log] with z hz
  change exp (v z) = exp a * exp (log (w z))
  rw [hz]; simp [w]

private lemma patch :
    ∃ (U : Set G) (F : G → G), IsOpen U ∧ 1 ∈ U ∧
      (∀ a, F a ∈ K) ∧
      (∀ a ∈ U, ∃ L, HasLeftDeriv F a L) ∧
      ∀ a ∈ U, ∀ b ∈ U, a⁻¹ * b ∈ K → F b = F a * (a⁻¹ * b) := by
  let P := (tangent K).toSubmodule.starProjection
  have pm x : P x ∈ tangent K := Submodule.starProjection_apply_mem _ _
  have pi {x} (hx : x ∈ tangent K) : P x = x := Submodule.starProjection_eq_self_iff.mpr hx
  obtain ⟨f, cf, f0, r, l⟩ := factorization P
  let u := f ∘ log
  let F := exp ∘ (P ∘ f) ∘ log
  have hm a : F a ∈ K := exp_mem (pm _)
  have hd : ∀ᶠ a in 𝓝 1, ∃ L, HasLeftDeriv F a L :=
    coord (P.contDiff.contDiffAt.comp _ cf)
  have he : ∀ᶠ p : G × G in 𝓝 (1, 1), p.1⁻¹ * p.2 ∈ K →
      F p.2 = F p.1 * (p.1⁻¹ * p.2) := by
    let k (p : G × G) := F p.1 * (p.1⁻¹ * p.2)
    let x (p : G × G) := u p.1 - P (u p.1) + log (k p)
    have t1 : Tendsto Prod.fst (𝓝 ((1 : G), (1 : G))) (𝓝 1) := continuous_fst.tendsto _
    have t2 : Tendsto Prod.snd (𝓝 ((1 : G), (1 : G))) (𝓝 1) := continuous_snd.tendsto _
    have tu : Tendsto (u ∘ Prod.fst) (𝓝 (1, (1 : G))) (𝓝 0) := by
      simpa [f0] using (cf.continuousAt.tendsto.comp tendsto_log).comp t1
    have tp : Tendsto (P ∘ u ∘ Prod.fst) (𝓝 (1, (1 : G))) (𝓝 0) := by
      simpa using (P.continuous.tendsto _).comp tu
    have tk : Tendsto k (𝓝 (1, 1)) (𝓝 1) := by
      simpa using! (tendsto_exp_zero.comp tp).mul (t1.inv.mul t2)
    have tx : Tendsto x (𝓝 (1, 1)) (𝓝 0) := by
      simpa using (tu.sub tp).add (tendsto_log.comp tk)
    filter_upwards [tx.eventually l, t1.eventually r, tk.eventually eventually_exp_log,
      tk.eventually (eventually_log_mem K)] with p hl hr hk hlog hk'
    have px : P (x p) = log (k p) := by
      unfold x
      rw [map_add, map_sub, pi (pm _), pi (hlog (K.mul_mem (hm _) hk')), sub_self, zero_add]
    have qx : x p - P (x p) = u p.1 - P (u p.1) := by rw [px]; exact add_sub_cancel_right ..
    have e : psi P (x p) = p.2 := by
      rw [psi, qx, px, hk]
      unfold k
      rw [← mul_assoc]
      change psi P (f (log p.1)) * _ = _
      rw [hr, mul_inv_cancel_left]
    rw [e] at hl
    change exp (P (f (log p.2))) = k p
    rw [hl, px, hk]
  rw [nhds_prod_eq] at he
  obtain ⟨v, hv, w, hw, e⟩ := mem_prod_iff.mp he
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hv hw) hd)
  exact ⟨U, F, ho, h1, hm, fun _ ha ↦ (hU ha).2,
    fun a ha b hb ↦ @e (a,b) ⟨(hU ha).1.1, (hU hb).1.2⟩⟩

open HasLeftDeriv

private lemma saturated (a : G) :
    ∃ (v : Set G) (F : G → G), IsOpen v ∧ a ∈ v ∧
      (∀ g, F g ∈ K) ∧
      (∀ g ∈ v, ∃ L, HasLeftDeriv F g L) ∧
      ∀ g ∈ v, ∀ k ∈ K, g * k ∈ v ∧ F (g * k) = F g * k := by
  classical
  obtain ⟨U, f, ho, h1, hm, hd, he⟩ := patch K
  let x (g k) := a⁻¹ * g * k
  let v := {g | ∃ k ∈ K, x g k ∈ U}
  choose b hb hu using show ∀ g, ∃ k ∈ K, g ∈ v → x g k ∈ U by
    intro g
    by_cases hg : g ∈ v
    · obtain ⟨k, hk, hx⟩ := hg
      exact ⟨k, hk, fun _ ↦ hx⟩
    · exact ⟨1, K.one_mem, fun h ↦ (hg h).elim⟩
  let F (g) := f (x g (b g)) * (b g)⁻¹
  have eq (g k) (hk : k ∈ K) (hx : x g k ∈ U) : F g = f (x g k) * k⁻¹ := by
    have e := he _ hx _ (hu g ⟨k, hk, hx⟩)
    rw [show (x g k)⁻¹ * x g (b g) = k⁻¹ * b g by simp [x, mul_assoc]] at e
    unfold F
    rw [e (K.mul_mem (K.inv_mem hk) (hb g))]
    group
  have op (g k) (hx : x g k ∈ U) : ∀ᶠ g' in 𝓝 g, x g' k ∈ U :=
    (((continuous_const.mul continuous_id).mul continuous_const).tendsto g).eventually
      (ho.mem_nhds hx)
  refine ⟨v, F, isOpen_iff_mem_nhds.mpr ?_, ⟨1, K.one_mem, by simpa [x]⟩,
    fun g ↦ K.mul_mem (hm _) (K.inv_mem (hb g)), ?_, ?_⟩
  · rintro g ⟨k, hk, hx⟩
    filter_upwards [op g k hx] with g' hx'
    exact ⟨k, hk, hx'⟩
  · rintro g ⟨k, hk, hx⟩
    obtain ⟨_, d⟩ := hd _ hx
    have dy := ((const g a⁻¹).mul (self g)).mul (const g k)
    exact ⟨_, ((d.comp (F := fun g ↦ x g k) dy).mul (const g k⁻¹)).congr
      ((op g k hx).mono fun g' hx' ↦ eq _ _ hk hx')⟩
  · rintro g ⟨b, hb, hx⟩ k hk
    have hp := K.mul_mem (K.inv_mem hk) hb
    have e : x (g * k) (k⁻¹ * b) = x g b := by unfold x; group
    refine ⟨⟨_, hp, by rwa [e]⟩, ?_⟩
    rw [eq g b hb hx, eq _ _ hp (by rwa [e]), e]
    group

end Slice

/-- Piecewise smooth projection onto a closed subgroup, equivariant for
right translation. -/
public lemma exists_slice [MeasurableSpace G] [BorelSpace G] :
    ∃ (τ : G → K), Measurable τ ∧ (∀ g (k : K), τ (g * k.val) = τ g * k) ∧
      ∃ s : ℕ → Set G, (⋃ i, s i) = Set.univ ∧ (∀ i, MeasurableSet (s i)) ∧
        ∀ i, ∃ F : G → G, Set.EqOn F (fun g ↦ (τ g).val) (s i) ∧
          ∀ g ∈ s i, ∃ L, HasLeftDeriv F g L ∧ RetractsTangent K L := by
  choose v F ho hv hm hd he using Slice.saturated K
  obtain ⟨T, hc, hu⟩ := TopologicalSpace.isOpen_iUnion_countable v ho
  rw [Set.eq_univ_of_forall (fun x ↦ Set.mem_iUnion.mpr ⟨x, hv x⟩)] at hu
  obtain ⟨a, rfl⟩ := hc.exists_eq_range (by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hu
    simp at hu
    exact hu.symm.subset (Set.mem_univ 1))
  let s := disjointed (fun i ↦ v (a i))
  have hs : (⋃ i, s i) = Set.univ := by
    unfold s
    rw [iUnion_disjointed]
    simpa using hu
  have ms : ∀ i, MeasurableSet (s i) := MeasurableSet.disjointed (fun i ↦ (ho _).measurableSet)
  have sub (i) : s i ⊆ v (a i) := disjointed_subset _ _
  let f (i) (g : s i) : K := ⟨F (a i) g, hm _ _⟩
  have mf i : Measurable (f i) := by
    have : ContinuousOn (F (a i)) (s i) :=
      fun g hg ↦ (hd _ g (sub _ hg)).choose_spec.continuousAt.continuousWithinAt
    exact this.domRestrict.measurable.subtype_mk
  have glue (i j) (g : G) (hi : g ∈ s i) (hj : g ∈ s j) :
      f i ⟨g, hi⟩ = f j ⟨g, hj⟩ := by
    rcases eq_or_ne i j with rfl|ne
    · rfl
    exact (Set.disjoint_left.mp (disjoint_disjointed _ ne) hi hj).elim
  refine ⟨_, measurable_liftCover s ms f mf glue hs, ?_, s, hs, ms, ?_⟩
  · intro g k
    obtain ⟨i, hg⟩ := Set.mem_iUnion.mp (hs.symm.subset (Set.mem_univ g))
    have iff b : g * k.val ∈ v b ↔ g ∈ v b :=
      ⟨fun h ↦ by simpa using (he _ _ h _ (K.inv_mem k.property)).1,
        fun h ↦ (he _ _ h _ k.property).1⟩
    have hg' : g * k.val ∈ s i := by
      simpa [s, disjointed_eq_inter_compl, iff] using hg
    rw [Set.liftCover_of_mem hg, Set.liftCover_of_mem hg']
    exact Subtype.ext (he _ _ (sub i hg) _ k.property).2
  · intro i
    refine ⟨F (a i), fun g hg ↦ by dsimp only; rw [Set.liftCover_of_mem hg], fun g hg ↦ ?_⟩
    obtain ⟨_, d⟩ := hd _ _ (sub i hg)
    exact ⟨_, d, d.retracts K (hm _) fun k hk ↦ (he _ _ (sub i hg) k hk).2⟩

end OAI.NumberTheory.Langlands.LieAlg
