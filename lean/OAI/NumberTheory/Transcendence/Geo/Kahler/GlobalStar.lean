module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.ManifoldIntegral
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LocalDirac

/-!
# Kähler star and adjoint

Globalize pointwise operators on a compact Kähler manifold. Derive
the Kähler identity for the adjoint by Stokes and abstract sl₂.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Set Filter Topology Module Form
open scoped ContDiff ComplexConjugate ComplexOrder

variable {X : Type*} [TopologicalSpace X] [Plots X] {n : ℕ}

/-- Kähler form. -/
structure KForm (X : Type*) [TopologicalSpace X] [Plots X] where
  form : Form X
  closed : d form = 0
  positive {n : ℕ} (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) :
    Positive (form.eval e.symm y)

@[expose] def KForm.scale (τ : KForm X) (c : ℂ) (hc : 0 < c) : KForm X where
  form := c • τ.form
  closed := by rw [map_smul, τ.closed, smul_zero]
  positive e _ hy := by rw [eval_smul]; exact (τ.positive e hy).smul c hc

lemma tests_chart (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) : Tests ⊤ e.symm y :=
  Tests.top (e.symm.smoothAt hy)

variable [CManifold X]

lemma form_ext {α β : Form X}
    (h : ∀ {n} (e : Chart X (Cn n)) y, y ∈ e.target →
      α.eval e.symm y = β.eval e.symm y) : α = β :=
  ext_chart (fun _ e y hy => h e y hy.1)

section

private lemma descend (op : ∀ {n}, Chart X (Cn n) → Cn n → End ℂ (Ext (Cn n)))
    (sm : ∀ {n} (e : Chart X (Cn n)) (α : Form X),
      ContDiffOn ℝ ∞ (fun y => op e y (α.eval e.symm y)) e.target)
    (glue : ∀ {n m} (e : Chart X (Cn n)) (g : Chart X (Cn m)) x,
      x ∈ e.source → x ∈ g.source →
      ∀ a,
        op e (e x) (Ext.pull (fderiv ℝ (g ∘ e.symm) (e x)) a) =
        Ext.pull (fderiv ℝ (g ∘ e.symm) (e x)) (op g (g x) a)) :
    ∃ A : End ℂ (Form X), ∀ {n} (e : Chart X (Cn n)) {y}, y ∈ e.target → ∀ α,
      (A α).eval e.symm y = op e y (α.eval e.symm y) := by
  let A (α : Form X) : Form X :=
    ofChart (fun _ e y => op e y (α.eval e.symm y))
      { smooth := fun e => ((smoothOn_iff e.open_target).mpr (sm e α)).mono inter_subset_left
        agree := fun e g x he hg _ => by
          rw [α.eval_chart_change e g he hg, glue e g x he hg] }
  have eq {n} (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α) :
      (A α).eval e.symm y = op e y (α.eval e.symm y) :=
    eval_ofChart e ⟨hy,trivial⟩
  exact ⟨⟨⟨A, fun _ _ => form_ext fun e _ hy => by simp [eq e hy]⟩,
    fun _ _ => form_ext fun e _ hy => by simp [eq e hy]⟩, eq⟩

private lemma descend_const (op : ∀ n, End ℂ (Ext (Cn n)))
    (h : ∀ {n m} (L : Cn n ≃L[ℂ] Cn m) a,
      let p := Ext.pull (L.toContinuousLinearMap.restrictScalars ℝ)
      op n (p a) = p (op m a)) :
    ∃ A : End ℂ (Form X), ∀ {n} (e : Chart X (Cn n)) {y}, y ∈ e.target → ∀ α,
      (A α).eval e.symm y = op n (α.eval e.symm y) := by
  refine descend (fun {n} _ _ => op n) (fun {n} e α =>
    ((LinearMap.toContinuousLinearMap (op n)).restrictScalars ℝ).contDiff.comp_contDiffOn (smooth_chart e α)) ?_
  intro n m e g x he hg a
  obtain ⟨L,hL⟩ := tangent_change he hg
  rw [← hL]
  exact h L a

private lemma rev_exists :
    ∃ A : End ℂ (Form X), ∀ {n} (e : Chart X (Cn n)) {y}, y ∈ e.target → ∀ α,
      (A α).eval e.symm y = rev (α.eval e.symm y) :=
  descend_const (fun _ => rev) (fun _ => rev_pull _)

/-- Degree-wise sign corresponding to reversal. -/
def reverseForm : End ℂ (Form X) := rev_exists.choose

lemma eval_reverseForm (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (reverseForm α).eval e.symm y = rev (α.eval e.symm y) :=
  rev_exists.choose_spec e hy α

lemma reverseForm_eq {k : ℤ} {α : Form X} (h : α.HasDeg k) :
    reverseForm α = revCoeff k • α :=
  form_ext fun e _ hy => by rw [eval_reverseForm e hy, rev_eq (h.eval ..), eval_smul]

lemma reverseForm_d (α : Form X) : reverseForm (d α) = d (sign (reverseForm α)) := by
  refine form_ext fun e _ hy => ?_
  have ht := tests_chart e hy
  rw [eval_reverseForm e hy, eval_d _ ht, eval_d _ ht, rev_d (α.differentiableAt_eval ht)]
  exact Ext.d_congr ((e.open_target.eventually_mem hy).mono fun _ hz => by
    rw [eval_sign, eval_reverseForm e hz])

private lemma C_exists :
    ∃ A : Form X ≃ₗ[ℂ] Form X, ∀ {n} (e : Chart X (Cn n)) {y}, y ∈ e.target → ∀ α,
      (A α).eval e.symm y = weil (α.eval e.symm y) := by
  obtain ⟨A,hA⟩ := descend_const (X := X) (fun _ => weil.toLinearMap)
    (fun L a => weil_pull _ (fun v => by rw [J_apply, J_apply]; exact map_smul L _ v) a)
  have sq (α) : A (A α) = sign α :=
    form_ext fun e _ hy => by
      rw [hA e hy, hA e hy, eval_sign]
      exact weil_weil _
  have inv (α) : A (A (A (A α))) = α := by rw [sq, sq, sign_sign]
  exact ⟨{ A with invFun := fun α => A (A (A α)), left_inv := inv, right_inv := inv }, hA⟩

/-- Weil operator. -/
def weilForm : Form X ≃ₗ[ℂ] Form X := C_exists.choose

lemma eval_weilForm (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (weilForm α).eval e.symm y = weil (α.eval e.symm y) :=
  C_exists.choose_spec e hy α

lemma eval_weilForm_symm (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (weilForm.symm α).eval e.symm y = weil.symm (α.eval e.symm y) :=
  weil.injective (by rw [← eval_weilForm e hy, LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply])

lemma weilForm_bar (α : Form X) : weilForm (bar α) = bar (weilForm α) :=
  form_ext fun e _ hy => by rw [eval_weilForm e hy, eval_bar, eval_bar, eval_weilForm e hy,
    weil_def, weil_def, Ext.bar_pull]

lemma weilForm_mul (α β : Form X) : weilForm (α * β) = weilForm α * weilForm β :=
  form_ext fun e _ hy => by simp [eval_weilForm e hy]

lemma weilForm_sq (α : Form X) : weilForm (weilForm α) = sign α :=
  form_ext fun e _ hy => by rw [eval_weilForm e hy, eval_weilForm e hy, weil_weil, eval_sign]

end

/-! ### Degree bound -/

section
variable [CompactSpace X]

lemma exists_dim_bound (X : Type*) [TopologicalSpace X] [Plots X]
    [CManifold X] [CompactSpace X] : ∃ d, ∀ x : X, cdim x ≤ d := by
  have h : Continuous (cdim : X → ℕ) := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_const.congr (EventuallyEq.symm (cdim_eventually x))
  exact ((isCompact_range h).bddAbove).imp fun _ hb x => hb (Set.mem_range_self x)

def dimBound (X : Type*) [TopologicalSpace X] [Plots X]
    [CManifold X] [CompactSpace X] : ℕ := (exists_dim_bound X).choose

lemma cdim_le (x : X) : cdim x ≤ dimBound X := (exists_dim_bound X).choose_spec x

lemma chart_dim_le (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) :
    finrank ℂ (Cn n) ≤ dimBound X := by
  simpa only [cn_dim, HasDim.cdim_eq ⟨e,e.map_target hy⟩] using cdim_le (e.symm y)

lemma sum_proj_bound {U : TopologicalSpace.Opens X} (α : Form X U) :
    ∑ k ∈ Finset.Icc 0 (2 * (dimBound X : ℤ)), proj k α = α :=
  sum_proj _ _ fun x _ => ⟨_, hasDim_cdim x,
    Finset.Icc_subset_Icc le_rfl (by have := cdim_le x; omega)⟩

@[elab_as_elim]
lemma degree_induction {U : TopologicalSpace.Opens X} {P : Form X U → Prop} (α : Form X U)
    (add : ∀ α β, P α → P β → P (α + β))
    (hom : ∀ (k : ℤ) α, α.HasDeg k → P α) : P α := by
  rw [← sum_proj_bound α]
  exact Finset.sum_induction _ P add (hom 0 0 (hasDeg_zero 0))
    (fun k _ => hom k _ (hasDeg_proj ..))

end

namespace KForm
variable (τ : KForm X)

lemma deg : τ.form.HasDeg 2 :=
  hasDeg_of_chart fun _ e _ hy => (τ.positive e hy.1).deg

lemma real : bar τ.form = τ.form :=
  form_ext fun e _ hy => by rw [eval_bar]; exact (τ.positive e hy).real

lemma sign_eq : sign τ.form = τ.form := by rw [τ.deg.sign_eq]; norm_num

lemma weil_eq : weilForm τ.form = τ.form :=
  form_ext fun e _ hy => by rw [eval_weilForm e hy]; exact (τ.positive e hy).weil_eq

private lemma lower_exists :
    ∃ A : End ℂ (Form X), ∀ {n} (e : Chart X (Cn n)) {y}, y ∈ e.target → ∀ α,
      (A α).eval e.symm y = lower (τ.form.eval e.symm y) (α.eval e.symm y) := by
  refine descend (fun e y => lower (τ.form.eval e.symm y))
    (fun e α => lower_smooth (smooth_chart e _) (fun _ => τ.positive e) (smooth_chart e α)) ?_
  intro n m e g x he hg a
  obtain ⟨L,hL⟩ := tangent_change he hg
  have h := (τ.form.eval_chart_change e g he hg).symm
  rw [← hL] at h ⊢
  exact (τ.positive e (e.map_source he)).lower_pull (τ.positive g (g.map_source hg))
    (L.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv h a

def L : End ℂ (Form X) := LinearMap.mulLeft ℂ τ.form
def Λ : End ℂ (Form X) := τ.lower_exists.choose
def H : End ℂ (Form X) := ⁅τ.L, τ.Λ⁆

omit [CManifold X] in
lemma L_apply (α : Form X) : τ.L α = τ.form * α := by rfl

lemma eval_Λ (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (τ.Λ α).eval e.symm y = lower (τ.form.eval e.symm y) (α.eval e.symm y) :=
  τ.lower_exists.choose_spec e hy α

lemma eval_H (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (τ.H α).eval e.symm y = extWeight (α.eval e.symm y) := by
  change (τ.L (τ.Λ α) - τ.Λ (τ.L α)).eval _ _ = _
  simp only [L_apply, eval_sub, eval_mul, eval_Λ τ e hy]
  exact (τ.positive e hy).comm _

lemma Λ_deg {k : ℤ} {α : Form X} (h : α.HasDeg k) : (τ.Λ α).HasDeg (k-2) :=
  hasDeg_of_chart fun _ e _ hy => by rw [τ.eval_Λ e hy.1]; exact lower_deg _ (h.eval ..)

lemma Λ_bar (α : Form X) : τ.Λ (bar α) = bar (τ.Λ α) :=
  form_ext fun e _ hy => by simp [τ.eval_Λ e hy, lower_bar]

lemma Λ_weil (α : Form X) : τ.Λ (weilForm α) = weilForm (τ.Λ α) :=
  form_ext fun e _ hy => by
    rw [τ.eval_Λ e hy, eval_weilForm e hy, eval_weilForm e hy, τ.eval_Λ e hy]
    exact (τ.positive e hy).lower_weil _

lemma weight_d : ⁅τ.H, (d : End ℂ (Form X))⁆ = d := by
  refine LinearMap.ext fun α => form_ext fun e _ hy => ?_
  have ht := tests_chart e hy
  change (τ.H (d α) - d (τ.H α)).eval _ _ = _
  have eq := Ext.d_congr ((e.open_target.eventually_mem hy).mono fun _ hz => τ.eval_H e hz α)
  rw [eval_sub, τ.eval_H e hy, eval_d _ ht, eval_d _ ht, eq]
  exact extWeight_d (α.differentiableAt_eval ht)

lemma d_L (α : Form X) : d (τ.L α) = τ.L (d α) := by
  rw [τ.L_apply, d_mul, τ.closed, zero_mul, zero_add, τ.sign_eq, τ.L_apply]

omit [CManifold X] in
lemma L_pow (n : ℕ) (α : Form X) : (τ.L ^ n) α = τ.form ^ n * α := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', End.mul_apply, ih, τ.L_apply, ← mul_assoc, ← pow_succ']

lemma H_eq {s : ℕ} (hd : PureDim X s) {k : ℤ} {α : Form X} :
    τ.H α = ((k:ℂ)-s) • α ↔ α.HasDeg k := by
  constructor
  · intro h
    refine hasDeg_of_chart fun n e y hy => hasDeg_of_extWeight ?_
    rw [← τ.eval_H e hy.1, h, eval_smul, cn_dim, pure_n hd e hy.1]
  · exact fun h => form_ext fun e _ hy => by
      rw [τ.eval_H e hy, extWeight_eq (h.eval ..), cn_dim, pure_n hd e hy, eval_smul]

variable [CompactSpace X]

@[expose] def triple : LefTriple ℂ (Form X) where
  h := τ.H
  e := τ.L
  f := τ.Λ
  ef := by rfl
  he := LinearMap.ext fun α => form_ext fun e _ hy => by
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.smul_apply,
      End.mul_apply, L_apply, eval_sub, eval_H τ e hy, eval_mul, eval_smul]
    exact LinearMap.congr_fun (τ.positive e hy).triple.he _
  hf := LinearMap.ext fun α => form_ext fun e _ hy => by
    simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, LinearMap.smul_apply,
      End.mul_apply, eval_Λ τ e hy, eval_sub, eval_H τ e hy, eval_smul]
    exact LinearMap.congr_fun (τ.positive e hy).triple.hf _
  nil_e := ⟨dimBound X + 1, LinearMap.ext fun α => form_ext fun e _ hy => by
    rw [τ.L_pow, eval_mul, eval_pow _ _ (tests_chart e hy),
      (τ.positive e hy).pow_eq_zero _ (Nat.lt_succ_of_le (chart_dim_le e hy)), zero_mul,
      LinearMap.zero_apply, eval_zero]⟩
  nil_f := ⟨dimBound X + 1, LinearMap.ext fun α => form_ext fun e y hy => by
    have h : Function.Semiconj (fun β : Form X => β.eval e.symm y)
        τ.Λ (lower (τ.form.eval e.symm y)) := τ.eval_Λ e hy
    rw [End.pow_apply]
    refine (h.iterate_right _ α).trans ?_
    rw [← End.pow_apply, lower_nil _ _ (Nat.lt_succ_of_le (chart_dim_le e hy))]
    simp⟩

lemma w_bar (α : Form X) : τ.triple.weyl (bar α) = bar (τ.triple.weyl α) :=
  (τ.triple.weyl_intertwine _ bar
    (fun β => by change bar (τ.form * β) = τ.form * bar β; rw [map_mul, τ.real])
    (fun β => (τ.Λ_bar β).symm) α).symm

lemma w_weil (α : Form X) :
    τ.triple.weyl (weilForm α) = weilForm (τ.triple.weyl α) :=
  (τ.triple.weyl_intertwine _ weilForm
    (fun β => by change weilForm (τ.form * β) = τ.form * weilForm β; rw [weilForm_mul, τ.weil_eq])
    (fun β => (τ.Λ_weil β).symm) α).symm

lemma w_deg {s : ℕ} (hd : PureDim X s) {k : ℤ} {α : Form X} (h : α.HasDeg k) :
    (τ.triple.weyl α).HasDeg (2 * (s : ℤ) - k) := by
  rw [← τ.H_eq hd]
  refine (τ.triple.h_weyl_of ((τ.H_eq hd).mpr h)).trans ?_
  push_cast
  congr 1; ring

lemma eval_w (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (τ.triple.weyl α).eval e.symm y =
      (τ.positive e hy).triple.weyl (α.eval e.symm y) := by
  rw [← evalLinear_apply, ← evalLinear_apply α]
  refine τ.triple.weyl_intertwine _ _ ?_ ?_ α
  · intro β
    rw [evalLinear_apply, evalLinear_apply]
    exact eval_mul τ.form β _ _
  · intro β
    rw [evalLinear_apply, evalLinear_apply]
    exact τ.eval_Λ e hy β

/-- Kähler star. -/
def S : Form X ≃ₗ[ℂ] Form X := weilForm.symm.trans τ.triple.weyl

lemma S_eq (α : Form X) : τ.S α = τ.triple.weyl (weilForm.symm α) := by rfl

lemma weil_S (α : Form X) : weilForm (τ.S α) = τ.triple.weyl α := by
  rw [τ.S_eq, ← τ.w_weil, LinearEquiv.apply_symm_apply]

lemma S_bar (α : Form X) : τ.S (bar α) = bar (τ.S α) :=
  weilForm.injective (by rw [τ.weil_S, weilForm_bar, τ.weil_S, τ.w_bar])

lemma eval_S (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (τ.S α).eval e.symm y = hstar (τ.form.eval e.symm y) (α.eval e.symm y) :=
  weil.injective (by rw [← eval_weilForm e hy, τ.weil_S, eval_w τ e hy,
    (τ.positive e hy).hstar_eq, AlgEquiv.apply_symm_apply])

lemma eval_S_symm (e : Chart X (Cn n)) {y} (hy : y ∈ e.target) (α : Form X) :
    (τ.S.symm α).eval e.symm y = (hstar (τ.form.eval e.symm y)).symm (α.eval e.symm y) :=
  (hstar _).injective (by rw [← eval_S τ e hy, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-- The formal adjoint of d. -/
def δ : End ℂ (Form X) :=
  -(τ.S.symm.toLinearMap.comp (d.comp τ.S.toLinearMap))

lemma δ_apply (α : Form X) : τ.δ α = -τ.S.symm (d (τ.S α)) := by rfl

lemma S_δ (α : Form X) : τ.S (τ.δ α) = -d (τ.S α) := by
  rw [τ.δ_apply, map_neg, LinearEquiv.apply_symm_apply]

lemma δ_bar (α : Form X) : τ.δ (bar α) = bar (τ.δ α) :=
  τ.S.injective (by rw [τ.S_δ, τ.S_bar, d_bar, τ.S_bar, τ.S_δ, map_neg])

lemma δ_δ (α : Form X) : τ.δ (τ.δ α) = 0 :=
  τ.S.injective (by rw [τ.S_δ, τ.S_δ, map_neg, d_d, map_zero]; simp)

/-- Kähler identity. -/
lemma δ_weil (α : Form X) :
    τ.δ (weilForm α) = -weilForm (τ.Λ (d α) - d (τ.Λ α)) := by
  apply τ.S.injective
  simp only [τ.S_δ, τ.S_eq, map_neg, LinearEquiv.symm_apply_apply]
  exact congrArg Neg.neg (τ.triple.weyl_operator_of_weight_one τ.weight_d
    (LinearMap.ext fun β => sub_eq_zero.mpr (τ.d_L β).symm) α)

variable [T2Space X]

/-! ### Hermitian inner product -/

def metric : Form X →ₗ⋆[ℂ] Form X →ₗ[ℂ] ℂ where
  toFun α :=
    { toFun := fun β => manifoldIntegral (reverseForm (bar α) * τ.S β)
      map_add' := by intros; rw [map_add, mul_add, map_add]
      map_smul' := by intros; rw [map_smul, mul_smul_comm, map_smul, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul]
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [bar_smul, map_smul, LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc, LinearMap.smul_apply]

lemma metric_apply (α β : Form X) :
    τ.metric α β = manifoldIntegral (reverseForm (bar α) * τ.S β) := by rfl

omit [T2Space X] in
lemma eval_density (e : Chart X (Cn n)) {y} (hy : y ∈ e.target)
    {m : ℕ} (b : Basis (Fin m) ℝ (Cn n)) (α β : Form X) :
    Ext.eval b ((reverseForm (bar α) * τ.S β).eval e.symm y) =
      density (τ.form.eval e.symm y) b (α.eval e.symm y) (β.eval e.symm y) := by
  rw [eval_mul, eval_reverseForm e hy, eval_bar, τ.eval_S e hy, density_def]

omit [CManifold X] [CompactSpace X] [T2Space X] in
lemma density_pos (e : Chart X (Cn n)) {y} (hy : y ∈ e.target)
    {m : ℕ} (b : Basis (Fin m) ℝ (Cn n)) (hb : Paired b)
    {a : Ext (Cn n)} (ha : a ≠ 0) :
    0 < density (τ.form.eval e.symm y) b a a := by
  rw [density_def]
  have p := τ.positive e hy
  exact p.density_pos (p.eval_pow_pos b hb) (by rw [finrank_eq_card_basis b, Fintype.card_fin]) ha

lemma metric_pos {α : Form X} (h : α ≠ 0) : 0 < τ.metric α α := by
  obtain ⟨x,hx⟩ : ∃ x, ¬α.ZeroAt x := by
    by_contra! h'
    exact h (ext_of_eqAt fun x _ => h' x)
  rw [τ.metric_apply]
  refine manifoldIntegral_pos _ ?_ x ?_
  · intro n e m b hb y hy
    rw [τ.eval_density e hy]
    by_cases hz : α.eval e.symm y = 0
    · rw [hz, map_zero]
    · exact (τ.density_pos e hy _ hb hz).le
  · intro n e m b hb he
    rw [τ.eval_density e (e.map_source he)]
    exact τ.density_pos e (e.map_source he) b hb (mt (zeroAt_chart e he).mpr hx)

lemma metric_nonneg (α : Form X) : 0 ≤ τ.metric α α := by
  by_cases h : α = 0
  · simp [h]
  · exact (τ.metric_pos h).le

lemma metric_conj (α β : Form X) : conj (τ.metric α β) = τ.metric β α := by
  have aim x y : (τ.metric x y).im + (τ.metric y x).im = 0 := by
    have self z : (τ.metric z z).im = 0 := (τ.metric_nonneg z).2.symm
    simpa only [map_add, LinearMap.add_apply, Complex.add_im, self, zero_add, add_zero] using self (y+x)
  apply Complex.ext
  · simpa [LinearMap.map_smulₛₗ, add_neg_eq_zero] using aim α (Complex.I • β)
  · exact neg_eq_of_add_eq_zero_right (aim α β)

@[expose, implicit_reducible] def core : InnerProductSpace.Core ℂ (Form X) where
  inner α β := τ.metric α β
  conj_inner_symm α β := τ.metric_conj β α
  re_inner_nonneg α := (τ.metric_nonneg α).1
  definite _ h := by_contra (fun ne => (τ.metric_pos ne).ne' h)
  add_left α β γ := LinearMap.congr_fun (map_add τ.metric α β) γ
  smul_left α β c := LinearMap.congr_fun (τ.metric.map_smulₛₗ c α) β

abbrev normed : NormedAddCommGroup (Form X) := τ.core.toNormedAddCommGroup

abbrev ips : letI := τ.normed; InnerProductSpace ℂ (Form X) :=
  InnerProductSpace.ofCore τ.core.toCore

lemma metric_d (α β : Form X) : τ.metric (d α) β = τ.metric α (τ.δ β) := by
  rw [τ.metric_apply, τ.metric_apply, ← d_bar, reverseForm_d, τ.S_δ, mul_neg, map_neg]
  have h := manifoldIntegral_stokes (sign (reverseForm (bar α)) * τ.S β)
  rw [d_mul, map_add, sign_sign] at h
  exact eq_neg_of_add_eq_zero_left h

lemma metric_δ (α β : Form X) : τ.metric (τ.δ α) β = τ.metric α (d β) := by
  rw [← τ.metric_conj, ← τ.metric_d, τ.metric_conj]

end KForm
end OAI.NumberTheory.Transcendence.Analytic.Kahler
