module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.SystemsCategory
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Mahler
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import OAI.NumberTheory.Transcendence.Groups.RSys.Cyclic
import OAI.NumberTheory.Transcendence.Groups.RSys.Polarization
import OAI.NumberTheory.Transcendence.MumfordTate.H.Envelopes
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace FiniteUpTo

variable {α β : Type*} {r : α → α → Prop} {s : Set α}

lemma of_keys (t : Set β) (ht : t.Finite) (p : α → β → Prop)
    (cover : ∀ a ∈ s, ∃ b ∈ t, p a b)
    (classify : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, p a b → p a' b → r a a') :
    FiniteUpTo r s := by
  classical
  let u := {b ∈ t | ∃ a ∈ s, p a b}
  have hu : u.Finite := ht.subset (Set.sep_subset _ _)
  have := hu.fintype
  choose f hf hp using fun b : u => b.prop.2
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro _ h
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h
    apply hf
  intro a ha
  obtain ⟨b, hb, h⟩ := cover a ha
  let i : u := ⟨b, hb, a, ha, h⟩
  exact ⟨_, Finset.mem_image_of_mem f (Finset.mem_univ i),
    classify a ha _ (hf i) b hb h (hp i)⟩

lemma of_cover (hr : ∀ a b c, r a b → r b c → r a c)
    [Finite β] (t : β → Set α) (sub : ∀ i, t i ⊆ s)
    (fin : ∀ i, FiniteUpTo r (t i))
    (cover : ∀ a ∈ s, ∃ i, ∃ b ∈ t i, r a b) :
    FiniteUpTo r s := by
  classical
  choose f hf hp using fin
  cases nonempty_fintype β
  refine ⟨Finset.univ.biUnion f, ?_, ?_⟩
  · intro _ h
    obtain ⟨i, -, h⟩ := Finset.mem_biUnion.mp h
    exact sub i (hf i _ h)
  intro a ha
  obtain ⟨i, b, hb, h⟩ := cover a ha
  obtain ⟨c, hc, h'⟩ := hp i b hb
  exact ⟨c, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩, hr _ _ _ h h'⟩

end FiniteUpTo

namespace Reduction

variable {n m I : Type} [Fintype n] [DecidableEq n] [Fintype m]

def Shortest (L : GL n ℝ) (δ : ℝ) : Prop :=
  ∀ x : n → ℤ, x ≠ 0 → δ ≤ ‖L.val *ᵥ Int.cast ∘ x‖

def bound (A : I → Matrix n n ℝ) (c : ℝ) (L : GL n ℝ) : Prop :=
  ∀ i, ‖L.val * A i * L⁻¹.val‖ ≤ c

def Controlled (A : I → Matrix n n ℤ) (B : Matrix n n ℤ) (c b δ d : ℝ) : Prop :=
  ∃ L : GL n ℝ, Shortest L δ ∧ |L.val.det| ≤ d ∧
    bound (fun i => (A i).map (Int.castRingHom ℝ)) c L ∧
      ‖L⁻¹.valᵀ * B.map (Int.castRingHom ℝ) * L⁻¹.val‖ ≤ b

omit [DecidableEq n] in
private lemma finite_of_compact {s : Set (Matrix n n ℝ)} (h : IsCompact s) :
    {A : Matrix n n ℤ | A.map (Int.castRingHom ℝ) ∈ s}.Finite := by
  have he := IsClosedEmbedding.piMap fun _ : n =>
    IsClosedEmbedding.piMap fun _ : n => Int.isClosedEmbedding_coe_real
  change IsCompact (X := n → n → ℝ) s at h
  exact (he.isCompact_preimage h).finite_of_discrete

section
variable [Arith.MahlerCompact.{0}] [Finite I]

private def key (A : I → Matrix n n ℤ) (B : Matrix n n ℤ) (M : GL n ℤ) :=
  (fun i => M⁻¹.val * A i * M.val, M.valᵀ * B * M.val)

private lemma keys (c b d : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Set ((I → Matrix n n ℤ) × Matrix n n ℤ), t.Finite ∧
      ∀ A B, Controlled A B c b δ d → ∃ M, key A B M ∈ t := by
  obtain ⟨S, hS, h⟩ := Arith.MahlerCompact.compact n d hδ
  have hA := finite_of_compact (((hS.prod (isCompact_closedBall (0 : Matrix n n ℝ) c))).image
    (f := fun x => x.1⁻¹.val * x.2 * x.1.val) (by fun_prop))
  have hB := finite_of_compact (((hS.prod (isCompact_closedBall (0 : Matrix n n ℝ) b))).image
    (f := fun x => x.1.valᵀ * x.2 * x.1.val) (by fun_prop))
  refine ⟨_, (Set.Finite.pi' fun _ => hA).prod hB, ?_⟩
  rintro A B ⟨L, hL, hd, ha, hb⟩
  obtain ⟨M, hM⟩ := h L hd hL
  refine ⟨M, fun i => ⟨(_, _), ⟨hM, mem_closedBall_zero_iff.mpr (ha i)⟩, ?_⟩,
    (_, _), ⟨hM, mem_closedBall_zero_iff.mpr hb⟩, ?_⟩
  · simp only [key, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc,
      Units.inv_mul_cancel_left]
    rfl
  · simp only [key, Units.val_mul, Matrix.map_mul, transpose_map, transpose_mul]
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc L.valᵀ, ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul]
    rfl

/-- Reducing tuples with operator, form, shortest and covolume control. -/
lemma finite {α : Type*} {r : α → α → Prop} {s : Set α}
    (A : α → I → Matrix n n ℤ) (B : α → Matrix n n ℤ)
    {c b δ d : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ s, Controlled (A x) (B x) c b δ d)
    (classify : ∀ x ∈ s, ∀ y ∈ s, ∀ M : GL n ℤ,
      (∀ i, M.val * A x i = A y i * M.val) →
      M.valᵀ * B y * M.val = B x → r x y) : FiniteUpTo r s := by
  obtain ⟨t, ht, p⟩ := keys (I := I) (n := n) c b d hδ
  refine FiniteUpTo.of_keys t ht (fun x k => ∃ M, key (A x) (B x) M = k) ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ := p _ _ (h x hx)
    exact ⟨_, hM, M, rfl⟩
  rintro x hx y hy _ - ⟨M, rfl⟩ ⟨N, e⟩
  obtain ⟨a, g⟩ := Prod.mk.inj e
  refine classify x hx y hy (N * M⁻¹) ?_ ?_
  · intro i
    simpa [Matrix.mul_assoc] using
      congrArg (fun z => N.val * (z * M⁻¹.val)) (congrFun a.symm i)
  · rw [Units.val_mul, transpose_mul, Matrix.mul_assoc _ _ (B y), Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * B y), g, Units.mul_inv_cancel_right,
      ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]

end

/-! ## Initial norm from embedding -/

lemma gram {A : Matrix n n ℝ} (h : A.PosDef) : ∃ L : GL n ℝ, A = L.valᵀ * L.val := by
  open scoped MatrixOrder in
    obtain ⟨_, ⟨L, rfl⟩, e⟩ :=
      CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp h.isStrictlyPositive
  exact ⟨L, by rw [← conjTranspose_eq_transpose_of_trivial]; exact e⟩

def box (m n : Type) (c : ℝ) : Set (Matrix m n ℝ) :=
  {M | ∀ i j, ‖M i j‖ ≤ c}

omit [DecidableEq n] [Fintype n] [Fintype m] in
lemma compact_box (c : ℝ) : IsCompact (box m n c) :=
  (isCompact_pi_infinite fun _ : m => isCompact_pi_infinite fun _ : n =>
    show IsCompact {x : ℝ | ‖x‖ ≤ c} from
      (show {x : ℝ | ‖x‖ ≤ c} = Metric.closedBall 0 c by ext; simp).symm ▸
        isCompact_closedBall 0 c)

private lemma factor (f : Matrix m n ℝ) (hi : Function.Injective f.mulVec) :
    ∃ L : GL n ℝ, ∃ O ∈ box m n 1, Oᵀ * O = 1 ∧ O * L.val = f := by
  classical
  obtain ⟨L, hL⟩ := gram (PosDef.one.conjTranspose_mul_mul_same hi)
  rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] at hL
  let O := f * L⁻¹.val
  have hO : Oᵀ * O = 1 := by
    rw [show O = _ from rfl, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc fᵀ,
      hL, Units.mul_inv_cancel_right, ← transpose_mul, Units.mul_inv, transpose_one]
  refine ⟨L, O, ?_, hO, ?_⟩
  · intro i j
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, sq]
    calc O i j * O i j ≤ (Oᵀ * O) j j :=
            Finset.single_le_sum (f := fun i => O i j * O i j)
              (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
         _ = 1 := by rw [hO, Matrix.one_apply_eq]
  · rw [show O = _ from rfl, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

variable (n) in
lemma bound_embedded [Finite I] (A : I → Matrix m m ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ (B : I → Matrix n n ℝ) (f : Matrix m n ℝ),
      Function.Injective f.mulVec →
      (∀ i, f * B i = A i * f) → ∃ L, bound B c L := by
  obtain ⟨c, hc⟩ := ((compact_box (m := m) (n := n) 1).prod
    (Set.finite_range A).isCompact).exists_bound_of_continuousOn
      (f := fun x => x.1ᵀ * x.2 * x.1) (by fun_prop)
  refine ⟨max 0 c, le_max_left .., fun B f hi h => ?_⟩

  obtain ⟨L, O, hO, e, rfl⟩ := factor f hi
  refine ⟨L, fun i => ?_⟩
  rw [show L.val * B i * L⁻¹.val = Oᵀ * A i * O from ?_]
  · exact (hc (_, _) ⟨hO, i, rfl⟩).trans (le_max_right ..)
  · rw [← Matrix.one_mul L.val, ← e, Matrix.mul_assoc Oᵀ,
      Matrix.mul_assoc Oᵀ, h, ← Matrix.mul_assoc (A i),
      ← Matrix.mul_assoc, Matrix.mul_assoc _ _ L⁻¹.val]
    rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc]

/-! ## Well-roundedness -/

variable {A : I → Matrix n n ℝ} {c : ℝ} {L : GL n ℝ}

lemma bound.centralizer (h : bound A c L) (T : GL n ℝ)
    (ht : ∀ i, Commute T.val (A i)) : bound A c (L * T) := by
  intro i
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.mul_assoc,
    Matrix.mul_assoc L.val, ← Matrix.mul_assoc T.val, (ht i).eq,
    Matrix.mul_assoc (A i), Units.mul_inv_cancel_left, ← Matrix.mul_assoc]
  apply h

lemma bound.scale (h : bound A c L) :
    ∃ L, bound A c L ∧ Shortest L 1 := by
  let r := ‖L⁻¹.val‖ + 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨T, hT⟩ : IsUnit (r • (1 : Matrix n n ℝ)) :=
    isUnit_one.smul (Units.mk0 r hr.ne')
  refine ⟨L * T, h.centralizer T (fun i => by rw [hT]; exact (Commute.one_left _).smul_left _),
    fun x hx => ?_⟩
  rw [Units.val_mul, hT, Matrix.mul_smul, Matrix.mul_one,
      smul_mulVec, norm_smul, Real.norm_of_nonneg hr.le]
  have hn := linfty_opNorm_mulVec L⁻¹.val (L.val *ᵥ Int.cast ∘ x)
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec] at hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  apply le_trans _ (mul_le_mul_of_nonneg_right (show ‖L⁻¹.val‖ ≤ r from le_add_of_nonneg_right
    zero_le_one) (norm_nonneg _))
  apply le_trans _ ((norm_le_pi_norm _ i).trans hn)
  rw [Function.comp_apply, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

def short (L : GL n ℝ) : Set (n → ℤ) :=
  {x | ‖L.val *ᵥ Int.cast ∘ x‖ ≤ 2}

private def span (L : GL n ℝ) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ ((fun x => Int.cast ∘ x) '' short L)

/-- The short-span can't be in the kernel of a centralizer element admitting
a lattice fixed vector. -/
def Rounded (A : I → Matrix n n ℝ) (L : GL n ℝ) : Prop :=
  ∀ Q : Matrix n n ℝ, (∀ i, Commute Q (A i)) →
    (∀ x ∈ short L, Q *ᵥ Int.cast ∘ x = 0) →
    ∀ y : n → ℤ, Q *ᵥ Int.cast ∘ y = Int.cast ∘ y → y = 0

private lemma small (L : GL n ℝ) (Q : Matrix n n ℝ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∃ T : GL n ℝ, T.val = 1 - t • Q ∧
      ∀ v, ‖L.val *ᵥ v‖ ≤ 2 * ‖L.val *ᵥ (T.val *ᵥ v)‖ := by
  let T (t : ℝ) := 1 - t • Q
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (T t).det :=
    ContinuousAt.eventually_lt continuousAt_const (by unfold T; fun_prop) (by simp [T])
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), ‖1 - L.val * T t * L⁻¹.val‖ < 1/2 :=
    ContinuousAt.eventually_lt (by unfold T; fun_prop) continuousAt_const (by simp [T])
  obtain ⟨t, ⟨hd, he⟩, ht⟩ :=
    ((h.and hc).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one))).exists
  obtain ⟨S, heq⟩ := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne')
  refine ⟨t, ht, S, heq, fun v => ?_⟩
  rw [heq]
  have b := (linfty_opNorm_mulVec _ (L.val *ᵥ v)).trans
    (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))
  rw [sub_mulVec, one_mulVec, mulVec_mulVec, Units.inv_mul_cancel_right,
    ← mulVec_mulVec] at b
  linarith [norm_sub_norm_le (L.val *ᵥ v) (L.val *ᵥ (T t *ᵥ v))]

lemma round (h : ∃ L, bound A c L) :
    ∃ L, bound A c L ∧ Shortest L 1 ∧ Rounded A L := by
  let s := {L | bound A c L ∧ Shortest L 1}
  have sne : s.Nonempty := h.choose_spec.scale
  obtain ⟨L, ⟨hL, hl⟩, hmax⟩ := WellFounded.wellFounded_iff_has_min.mp
    (wellFounded_gt.onFun (f := span)) s sne
  refine ⟨L, hL, hl, ?_⟩
  intro Q hQ h0 y hy
  obtain ⟨t, ⟨ht, ht'⟩, T, hT, hs⟩ := small L Q
  have ker : span L ≤ Q.mulVecLin.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx)
  have fix {x} (hx : x ∈ span L) : T.val *ᵥ x = x := by
    have : Q *ᵥ x = 0 := ker hx
    simp [hT, sub_mulVec, smul_mulVec, this]
  have iter (k : ℕ) : L * T ^ k ∈ s ∧ span L ≤ span (L * T ^ k) := by
    induction k with
    | zero => rw [pow_zero, mul_one]; exact ⟨⟨hL, hl⟩, le_rfl⟩
    | succ k ih =>
      have back : span (L * T ^ k) ≤ span L :=
        by_contra fun hn => hmax _ ih.1 (lt_of_le_not_ge ih.2 hn)
      let R := L * T ^ k
      rw [pow_succ, ← mul_assoc]
      have step {x} (hx : x ∈ short R) :
          (R * T).val *ᵥ Int.cast ∘ x = R.val *ᵥ Int.cast ∘ x := by
        rw [Units.val_mul, ← mulVec_mulVec, fix (back (Submodule.subset_span ⟨x, hx, rfl⟩))]
      refine ⟨⟨ih.1.1.centralizer T (fun i => ?_), fun x hx => ?_⟩, ih.2.trans ?_⟩
      · rw [hT]
        exact (Commute.one_left _).sub_left ((hQ i).smul_left t)
      · by_cases hv : x ∈ short R
        · rw [step hv]; exact ih.1.2 x hx
        · rw [mul_assoc, ← pow_succ, pow_succ', Units.val_mul, Units.val_mul,
            ← mulVec_mulVec, ← mulVec_mulVec]
          have hv' : 2 < ‖(L * T ^ k).val *ᵥ Int.cast ∘ x‖ := lt_of_not_ge hv
          rw [Units.val_mul, ← mulVec_mulVec] at hv'
          linarith only [hv'.trans_le (hs _)]
      · refine Submodule.span_mono (Set.image_mono ?_)
        intro x hx
        show ‖(R * T).val *ᵥ Int.cast ∘ x‖ ≤ 2
        rw [step hx]; exact hx
  have eig (k : ℕ) :
      (T ^ k).val *ᵥ Int.cast ∘ y = (1 - t) ^ k • ((Int.cast : ℤ → ℝ) ∘ y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' T, Units.val_mul, ← mulVec_mulVec, ih, mulVec_smul,
        hT, sub_mulVec, smul_mulVec, hy, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have hnet : Tendsto (fun k : ℕ => (L * T ^ k).val *ᵥ Int.cast ∘ y) atTop (𝓝 0) := by
    simp_rw [Units.val_mul, ← mulVec_mulVec, eig, mulVec_smul]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr ht'.le) (sub_lt_self 1 ht)).smul_const (L.val *ᵥ Int.cast ∘ y)
  obtain ⟨k, hk⟩ := (hnet.norm.eventually (gt_mem_nhds (by simp : ‖(0 : n → ℝ)‖ < 1))).exists
  exact by_contra fun hn => hk.not_ge ((iter k).1.2 y hn)

/-! ## Determinant bounds -/

variable (n) in
def volLimit (r : ℝ) : ℝ :=
  ((compact_box (m := n) (n := n) r).exists_bound_of_continuousOn
    continuous_id.matrix_det.continuousOn).choose

lemma det_limit (T : Set (n → ℤ)) (r : ℝ)
    (hT : Submodule.span ℂ ((fun x => (Int.cast : ℤ → ℂ) ∘ x) '' T) = ⊤)
    (h : ∀ x ∈ T, ‖L.val *ᵥ Int.cast ∘ x‖ ≤ r) :
    |L.val.det| ≤ volLimit n r := by
  obtain ⟨b, hb, hspan, hi⟩ :=
    exists_linearIndependent ℂ ((fun x => (Int.cast : ℤ → ℂ) ∘ x) '' T)
  let e := (Pi.basisFun ℂ n).indexEquiv (Module.Basis.mk hi
      (by rw [Subtype.range_coe, hspan, hT]))
  choose x hx he using fun i => hb (e i).prop
  let M := (Matrix.of x)ᵀ
  have nz : M.det ≠ 0 := by
    have hc : ((Int.castRingHom ℂ).mapMatrix M).col = Subtype.val ∘ e := funext he
    have nz : (Int.castRingHom ℂ) M.det ≠ 0 := by
      rw [RingHom.map_det, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
        ← linearIndependent_cols_iff_isUnit, hc]
      exact hi.comp _ e.injective
    exact fun hn => nz (by rw [hn, map_zero])
  let R := Int.castRingHom ℝ
  have ha : 1 ≤ |(R.mapMatrix M).det| := by
    rw [← RingHom.map_det]
    change 1 ≤ |(M.det : ℝ)|
    exact_mod_cast Int.one_le_abs nz
  refine (le_mul_of_one_le_right (abs_nonneg _) ha).trans ?_
  rw [← abs_mul, ← det_mul]
  exact ((compact_box (m := n) (n := n) r).exists_bound_of_continuousOn
    continuous_id.matrix_det.continuousOn).choose_spec _
      (fun i j => (norm_le_pi_norm _ i).trans (h _ (hx j)))

lemma bound.short {A : I → Matrix n n ℤ}
    (hc : 0 ≤ c)
    (h : bound (fun i => (A i).map (Int.castRingHom ℝ)) c L)
    {x} (hx : x ∈ short L) (i) :
    ‖L.val *ᵥ Int.cast ∘ (A i *ᵥ x)‖ ≤ c * 2 := by
  have ht := (linfty_opNorm_mulVec _ _).trans (mul_le_mul (h i) hx (norm_nonneg _) hc)
  rw [mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec] at ht
  rwa [show Int.cast ∘ (A i *ᵥ x) = _ from funext ((Int.castRingHom ℝ).map_mulVec _ _)]

/-! ## Polarizations

For fixed system and one polarization `B₀`, another polarization `B` has
`B=B₀D` where `D` centralizes the tuple. Here we show that `B` differs
from `B₀` by a change of basis in the real centralizer of the tuple.
Thus we can take that change of basis as our reducing norm, keeping the
bounds on the tuple, while also controlling the form.
-/

open scoped MatrixOrder in
private lemma gram_comm {A : Matrix n n ℝ} (h : A.PosDef) :
    ∃ S : GL n ℝ, S.valᵀ * S.val = A ∧ ∀ M, Commute A M → Commute S.val M := by
  have hs := h.isStrictlyPositive
  have ht := hs.sqrt
  refine ⟨ht.isUnit.unit, ?_, fun M hm => hm.cfcₙ_nnreal _⟩
  change (CFC.sqrt A)ᵀ * CFC.sqrt A = A
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    ht.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self A hs.nonneg]

private lemma commute_conj {A B : Matrix n n ℝ} (h : Commute A B) (L : GL n ℝ) :
    Commute (L.val * A * L⁻¹.val) (L.val * B * L⁻¹.val) := by
  simp only [Commute, SemiconjBy, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [← Matrix.mul_assoc A, h.eq, Matrix.mul_assoc]

lemma relative_gram {Q Q' D : Matrix n n ℝ}
    (h : Q.PosDef) (h' : Q'.PosDef) (he : Q * D = Q') :
    ∃ L : GL n ℝ, L.valᵀ * Q * L.val = Q' ∧ ∀ M, Commute D M → Commute L.val M := by
  obtain ⟨T, hT⟩ := gram h
  obtain ⟨S, hS, hc⟩ := gram_comm (h'.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr T⁻¹.isUnit))
  rw [conjTranspose_eq_transpose_of_trivial] at hS hc
  have e : T⁻¹.valᵀ * Q' * T⁻¹.val = T.val * D * T⁻¹.val := by
    rw [← he, hT, ← Matrix.mul_assoc _ _ D, ← Matrix.mul_assoc _ _ T.val,
      ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]
  refine ⟨T⁻¹ * S * T, ?_, fun M hm => ?_⟩
  · rw [hT, Matrix.mul_assoc _ _ (T⁻¹ * S * T).val, Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, Units.val_mul, Units.val_mul,
      Matrix.mul_assoc T⁻¹.val, Units.mul_inv_cancel_left, transpose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.valᵀ, hS, Units.inv_mul_cancel_right,
      ← Matrix.mul_assoc, ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul]
  · rw [e] at hc
    have := commute_conj (hc _ (commute_conj hm T)) T⁻¹
    simpa [Matrix.mul_assoc] using this

lemma align {B₀ B D R : Matrix n n ℝ} (h₀ : (B₀ * R).PosDef)
    (h : (B * R).PosDef) (he : B₀ * D = B) (hr : Commute D R) :
    ∃ L : GL n ℝ, L.valᵀ * B₀ * L.val = B ∧ ∀ M, Commute D M → Commute L.val M := by
  have e : B₀ * R * D = B * R := by
    rw [Matrix.mul_assoc, ← hr.eq, ← Matrix.mul_assoc, he]
  obtain ⟨L, hL, hc⟩ := relative_gram h₀ h e
  refine ⟨L, (IsUnit.mul_iff.mp h.isUnit).2.mul_right_cancel ?_, hc⟩
  rw [Matrix.mul_assoc, (hc R hr).eq, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ R, hL]

lemma cast_det (B : Matrix n n ℤ) :
    (B.map (Int.castRingHom ℝ)).det = B.det := (RingHom.map_det _ _).symm

private lemma det_align {B₀ B : Matrix n n ℤ} (h₀ : B₀.det ≠ 0)
    (h : L.valᵀ * B₀.map (Int.castRingHom ℝ) * L.val = B.map (Int.castRingHom ℝ))
    {d : ℕ} (hd : B.det.natAbs ≤ d) :
    |L.val.det| ≤ Real.sqrt d := by
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hb : 1 ≤ |(B₀.det : ℝ)| := by exact_mod_cast Int.one_le_abs h₀
  refine (le_mul_of_one_le_right (sq_nonneg _) hb).trans ?_
  rw [← cast_det, sq, mul_right_comm, ← abs_mul, ← abs_mul,
    ← det_transpose L.val, ← det_mul, det_transpose, ← det_mul, h, cast_det,
    ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast hd

/-- The form paired with all operator images detects nonzero vectors.
This will follow from Hodge positivity and the spanning of the Weil operator. -/
def Detects (A : I → Matrix n n ℤ) (B : Matrix n n ℤ) : Prop :=
  ∀ x : n → ℤ, x ≠ 0 → ∃ i, x ⬝ᵥ (B * A i) *ᵥ x ≠ 0

omit [DecidableEq n] in
lemma map_dot {R : Type*} [CommSemiring R] (g : ℤ →+* R)
    (A B : Matrix n n ℤ) (x : n → ℤ) :
    g (x ⬝ᵥ (B * A) *ᵥ x) =
      g ∘ x ⬝ᵥ (B.map g * A.map g) *ᵥ (g ∘ x) := by
  rw [RingHom.map_dotProduct, show g ∘ _ = _ from funext (g.map_mulVec (B * A) x), Matrix.map_mul]

local notation "r" => Int.castRingHom ℝ

lemma polar_control [Finite I] (A : I → Matrix n n ℤ) {B₀ : Matrix n n ℤ} {R : Matrix n n ℝ}
    (h₀ : (B₀.map r * R).PosDef) (d : ℕ) :
    ∃ c b δ, 0 < δ ∧ ∀ (B : Matrix n n ℤ) (D : Matrix n n ℝ),
      (B.map r * R).PosDef → B.det.natAbs ≤ d →
      Detects A B → B₀.map r * D = B.map r →
      Commute D R → (∀ i, Commute D ((A i).map r)) →
      Controlled A B c b δ (Real.sqrt d) := by
  have nz := (IsUnit.mul_iff.mp h₀.isUnit).1
  rw [isUnit_iff_isUnit_det, cast_det, isUnit_iff_ne_zero, Int.cast_ne_zero] at nz
  obtain ⟨c, hc⟩ := (Set.finite_range (fun i => ‖(A i).map r‖)).bddAbove
  have hev : ∀ᶠ v in 𝓝 (0 : n → ℝ),
      ∀ i, |v ⬝ᵥ (B₀.map r * (A i).map r) *ᵥ v| < 1 :=
    eventually_all.mpr fun i =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨c, ‖B₀.map r‖, δ, hδ, ?_⟩
  intro B D h hd detc he hr ha
  obtain ⟨L, hL, comm⟩ := align h₀ h he hr
  refine ⟨L, ?_, det_align nz hL hd, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := detc x hx
    have ho : 1 ≤ |r (x ⬝ᵥ (B * A i) *ᵥ x)| := by
      simp only [Int.coe_castRingHom]
      exact_mod_cast Int.one_le_abs hi
    rw [map_dot, ← hL, Matrix.mul_assoc, (comm _ (ha i)).eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ _ ((A i).map r),
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at ho
    by_contra! hn
    exact (hsmall (by rw [dist_zero_right]; exact hn) i).not_ge ho
  · intro i
    rw [(comm _ (ha i)).eq, Units.mul_inv_cancel_right]
    exact hc ⟨i, rfl⟩
  · rw [← hL, Matrix.mul_assoc, Units.mul_inv_cancel_right, ← Matrix.mul_assoc,
      ← transpose_mul, Units.mul_inv, transpose_one, Matrix.one_mul]

end Reduction

/-! ## System lemmas -/

open Groups Function
open scoped ComplexOrder

variable {K : IntermediateField ℚ ℂ} {P : Pred K}
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {X Y : Sys K n}

local notation "ι" => Complex.ofRealHom
local notation "zc" => algebraMap ℤ ℂ
local notation "zr" => Int.castRingHom ℝ

lemma splitsAll_iso {Z : Sys K m} (hx : X.SplitsAll) (h : X.Isomorphic Z) :
    Z.SplitsAll := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg, -, he⟩ := hf.exists_inverse hb
  intro U hU
  obtain ⟨p, hp, hr, hfix⟩ := hx _ (hU.comap hf)
  refine ⟨_, hf.comp (hp.comp hg), fun x => ?_, fun x h => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hr _
  · have : f *ᵥ (g *ᵥ x) = x := by rw [mulVec_mulVec, he, one_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hfix _ (_ : f *ᵥ (g *ᵥ x) ∈ U), this]
    rwa [this]

lemma IntegralIso.isomorphic (h : IntegralIso X Y) : X.Isomorphic Y := by
  obtain ⟨M, hM⟩ := h
  exact ⟨_, hM, mbij_gl (GeneralLinearGroup.map zc M)⟩

variable {target : ℤ → Sys K Unit} {B₀ B : Matrix n n ℤ}

lemma IntegralPolarized.splits (h : IntegralPolarized X target B) : X.SplitsAll := by
  obtain ⟨w, -, hp⟩ := h
  intro U hU
  obtain ⟨f, hf, hi, rfl⟩ := RSys.Polarizable.projector ⟨_, hp⟩ hU
  refine ⟨_, hf, fun x => ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  change f *ᵥ (f *ᵥ x) = _
  rw [mulVec_mulVec, hi]; rfl

lemma IntegralPolarized.relative (h₀ : IntegralPolarized X target B₀)
    (h : IntegralPolarized X target B) :
    ∃ D, X.IsHom X D ∧ B₀.map zc * D = B.map zc := by
  cases isEmpty_or_nonempty n
  · exact ⟨_, X.isHom_id, Subsingleton.elim ..⟩
  obtain ⟨w, hw, hp⟩ := h₀
  obtain ⟨w', hw', hp'⟩ := h
  obtain rfl := hw.unique hw'
  obtain ⟨_, hf, -, he⟩ := hp.isHom.exists_inverse (mbij_gl hp.isUnit.unit)
  exact ⟨_, hf.comp hp'.isHom, by rw [← Matrix.mul_assoc, he, Matrix.one_mul]⟩

lemma IntegralPolarized.transport (h : IntegralPolarized X target B)
    (hxy : IntegralIso X Y) :
    ∃ C : Matrix n n ℤ, IntegralPolarized Y target C ∧
      C.det.natAbs = B.det.natAbs ∧ PolarizedIso (X, B) (Y, C) := by
  obtain ⟨w, hw, hp⟩ := h
  obtain ⟨M, hf⟩ := hxy
  change X.IsHom Y (GeneralLinearGroup.map zc M).val at hf
  have hi := (mbij_gl (GeneralLinearGroup.map zc M)⁻¹).injective
  refine ⟨M⁻¹.valᵀ * B * M⁻¹.val, ⟨w, hw.of_mono hf.inv hi, ?_⟩,
    ?_, M, hf, ?_⟩
  · rw [Matrix.map_mul, Matrix.map_mul, transpose_map]
    exact hp.pullback hf.inv hi
  · rw [det_mul, det_mul, det_transpose, Int.natAbs_mul, Int.natAbs_mul,
      Int.isUnit_iff_natAbs_eq.mp ((isUnit_iff_isUnit_det _).mp M⁻¹.isUnit),
      one_mul, mul_one]
  · dsimp
    rw [Matrix.mul_assoc, Units.inv_mul_cancel_right, ← Matrix.mul_assoc,
      ← transpose_mul, Units.inv_mul, transpose_one, Matrix.one_mul]

lemma PolarizedIso.trans {x y z : Sys K n × Matrix n n ℤ}
    (h : PolarizedIso x y) (h' : PolarizedIso y z) : PolarizedIso x z := by
  obtain ⟨M, hf, hM⟩ := h
  obtain ⟨N, hg, hN⟩ := h'
  refine ⟨N * M, ?_, ?_⟩
  · rw [Units.val_mul, Matrix.map_mul]
    exact hg.comp hf
  · rw [Units.val_mul, transpose_mul, Matrix.mul_assoc _ _ z.2, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ N.val, hN, hM]

/-! ## Passing to reals -/

namespace RealPart

section
omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma lift {D : Matrix m n ℂ} (h : IsRationalPoint ℚ D) :
    ∃ M : Matrix m n ℝ, M.map ι = D :=
  isRationalPoint_matrix_iff_range.mp (h.of_rat ℝ)

lemma up (M : Matrix m n ℤ) : (M.map zr).map ι = M.map zc := by
  ext; simp

lemma upVec (x : n → ℤ) :
    ι ∘ Int.cast ∘ x = (Int.cast : ℤ → ℂ) ∘ x := by ext; simp

end
omit [DecidableEq n] [Fintype m] [DecidableEq m]
lemma inj {M : Matrix m n ℝ} (h : Injective (M.map ι).mulVec) :
    Injective M.mulVec := by
  intro x y e
  apply (ι).injective.comp_left
  apply h
  ext
  rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, e]

lemma up_mulVec (M : Matrix m n ℝ) (x : n → ℤ) :
    ι ∘ (M *ᵥ Int.cast ∘ x) = M.map ι *ᵥ Int.cast ∘ x := by
  rw [← upVec]; exact funext ((ι).map_mulVec M _)

lemma reMulL (A : Matrix n n ℝ) (B : Matrix n n ℂ) :
    A * B.map Complex.re = (A.map ι * B).map Complex.re := by
  ext; simp [Matrix.mul_apply, Complex.re_sum]

lemma reMulR (A : Matrix n n ℝ) (B : Matrix n n ℂ) :
    B.map Complex.re * A = (B * A.map ι).map Complex.re := by
  ext; simp [Matrix.mul_apply, Complex.re_sum]

lemma pos {A : Matrix n n ℂ} (h : A.PosDef) : (A.map Complex.re).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
  · ext i j
    simpa using congrArg Complex.re (h.isHermitian.apply i j)
  · have : ι ∘ x ≠ 0 := by simpa using (ι).injective.comp_left.ne hx
    simpa [mulVec, dotProduct, Complex.re_sum] using
      (Complex.pos_iff.mp (h.dotProduct_mulVec_pos this)).1

end RealPart

namespace Envelope

open Reduction

variable {ℓ : Nat.Primes} {U : Submodule ℂ (GK K → ℂ)}
local notation "Q₀" => Restricted P ℓ U
variable (E : Envelope (Restricted P ℓ U))

/-- Integral marks, on the integral systems of interest. -/
def marks (X : Sys K n) (i : E.idx) : Matrix n n ℤ :=
  invFun (·.map zc) (E.op X i)

variable (g : Good P)
include g

lemma marks_eq (hx : WithZ Q₀ X) (i) : (E.marks X i).map zc = E.op X i :=
  invFun_eq ((E.op_int hx.1 (g.etale hx.1.1) hx.2 i).int_matrix)

lemma marks_classify (hx : WithZ Q₀ X) (hy : WithZ Q₀ Y) {f : Matrix n n ℤ}
    (h : ∀ i, f * E.marks X i = E.marks Y i * f) :
    X.IsHom Y (f.map zc) := by
  refine ((g.compare (g.toTensorClosed.sum hx.1.1 hy.1.1)).isHom_iff_et ℓ).mpr
    ⟨(Over.intMap f).rational, E.intertwines hx.1 hy.1 (fun i => ?_) ℓ⟩
  rw [← E.marks_eq g hx, ← E.marks_eq g hy, ← Matrix.map_mul, ← Matrix.map_mul, h]

lemma marks_comm (hx : WithZ Q₀ X) {D : Matrix n n ℝ}
    (h : X.IsHom X (D.map ι)) (i) :
    Commute D ((E.marks X i).map zr) := by
  apply Matrix.map_injective (ι).injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, RealPart.up, E.marks_eq g hx]
  exact E.comm i h

lemma marks_generate (hx : WithZ Q₀ X) {x : n → ℂ} (V : Submodule ℂ (n → ℂ))
    (h : ∀ i, (E.marks X i).map zc *ᵥ x ∈ V)
    {M} (hM : M ∈ X.group) : M.val *ᵥ x ∈ V := by
  let act : Matrix n n ℂ →ₗ[ℂ] (n → ℂ) :=
    ⟨⟨fun A => A *ᵥ x, fun _ _ => add_mulVec ..⟩, fun _ _ => smul_mulVec ..⟩
  refine g.group_in hx.1.1 (V.comap act) ℓ (fun σ => ?_) hM
  rw [E.expansion hx.1]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [← E.marks_eq g hx]
  exact h i

/-! ### Unpolarized reduction -/

lemma zero_if_round (hx : WithZ Q₀ X) {L}
    (hr : Rounded (fun i => (E.marks X i).map zr) L)
    {f : Matrix n n ℂ} (hf : X.IsHom X f)
    (hid : f * f = f)
    (h0 : ∀ x ∈ short L, f *ᵥ Int.cast ∘ x = 0) : f = 0 := by
  obtain ⟨D, rfl⟩ := RealPart.lift hf.rat
  have h0' (x) (hx : x ∈ short L) : D *ᵥ Int.cast ∘ x = 0 := by
    apply (ι).injective.comp_left
    dsimp only
    rw [RealPart.up_mulVec, h0 x hx]
    ext; simp
  obtain ⟨d, hd, hd'⟩ := clear_int hf.rat
  obtain ⟨A, hA⟩ := hd'.int_matrix
  have eq : D.map ι * A.map zc = A.map zc := by rw [hA, Matrix.mul_smul, hid]
  have hc (j : n) : A.col j = 0 := by
    apply hr D (E.marks_comm g hx hf) h0'
    apply (ι).injective.comp_left
    dsimp only
    rw [RealPart.up_mulVec, RealPart.upVec]
    exact congrArg (fun M => M.col j) eq
  have : A = 0 := Matrix.ext fun i j => congrFun (hc j) i
  rw [this, Matrix.map_zero, eq_comm, smul_eq_zero] at hA
  exact hA.resolve_left (Int.cast_ne_zero.mpr hd)
  exact map_zero _

lemma unpolar (hx : WithZ Q₀ X) (hs : X.SplitsAll)
    {c : ℝ} (hc : 0 ≤ c) (h : ∃ L, bound (fun i => (E.marks X i).map zr) c L) :
    Controlled (E.marks X) 0 c 0 1 (volLimit n (c*2)) := by
  obtain ⟨L, hb, hl, hr⟩ := Reduction.round h
  let s : Set (n → ℂ) := (fun x => Int.cast ∘ x) '' short L
  have over : DefinedOver ℚ s := by
    rintro σ - _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, funext fun i => (map_intCast σ _).symm⟩
  have full : glOrbitSpan X.group s = ⊤ := by
    obtain ⟨p, hp, him, hfix⟩ := hs _ (X.isSub_glOrbitSpan over)
    have hid : p * p = p := ext_iff_mulVec.mpr fun x => by
      rw [← mulVec_mulVec, hfix _ (him _)]
    have he : 1 - p = 0 := by
      apply E.zero_if_round g hx hr (X.isHom_id.sub hp)
      · rw [sub_mul, mul_sub p, hid, Matrix.mul_one, sub_self, sub_zero, Matrix.one_mul]
      · intro x hx
        rw [sub_mulVec, one_mulVec, hfix _ (mem_glOrbitSpan _ s ⟨x, hx, rfl⟩), sub_self]
    apply top_unique
    intro x _
    simpa [← sub_eq_zero.mp he] using him x
  refine ⟨L, hl, det_limit {y | ‖L.val *ᵥ Int.cast ∘ y‖ ≤ c*2} _ ?_ (fun _ => id), hb, ?_⟩
  · apply top_unique
    rw [← full, glOrbitSpan_le]
    rintro M hM _ ⟨x, hv, rfl⟩
    refine E.marks_generate g hx _ (fun i => ?_) hM
    exact Submodule.subset_span ⟨_, hb.short hc hv i, funext ((zc).map_mulVec _ _)⟩
  · rw [Matrix.map_zero, Matrix.mul_zero, Matrix.zero_mul, norm_zero]
    exact map_zero _

include E
variable [Arith.MahlerCompact.{0}]

lemma finite_integral (s : Set (Sys K n))
    (hs : ∀ X ∈ s, WithZ Q₀ X ∧ X.SplitsAll) :
    FiniteUpTo IntegralIso s := by
  choose D hD using fun i => RealPart.lift (E.op_rat
    (E.power_mem g.toTensorClosed (Fintype.card n)) i)
  obtain ⟨c, hc, hb⟩ := bound_embedded n D
  refine Reduction.finite E.marks (fun _ => 0) zero_lt_one
    (fun X hx => E.unpolar g (hs X hx).1 (hs X hx).2 hc ?_)
    (fun X hx Y hy M h _ =>
      ⟨M, E.marks_classify g (hs X hx).1 (hs Y hy).1 h⟩)
  obtain ⟨f, hf, hi⟩ := E.embed (hs X hx).1.1 le_rfl
  obtain ⟨M, rfl⟩ := RealPart.lift hf.rat
  refine hb _ M (RealPart.inj hi) fun i => ?_
  apply Matrix.map_injective (ι).injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, RealPart.up, E.marks_eq g (hs X hx).1, hD]
  exact E.comm i hf

lemma finite_rational (s : Set (Sys K n))
    (hs : ∀ X ∈ s, Q₀ X ∧ X.SplitsAll) :
    FiniteUpTo RSys.Isomorphic s := by
  obtain ⟨t, -, ht⟩ := E.finite_integral g {X : Sys K n | WithZ Q₀ X ∧ X.SplitsAll} (fun _ => id)
  refine FiniteUpTo.of_keys _ t.finite_toSet RSys.Isomorphic ?_
    (fun _ _ _ _ _ _ h h' => h.trans h'.symm)
  intro X hx
  obtain ⟨Y, hxy, -, hy⟩ := g.exists_Z (hs X hx).1.1
  obtain ⟨Z, hz, hyz⟩ := ht Y ⟨⟨Restricted.iso g.toTensorClosed (hs X hx).1 hxy, hy⟩,
    splitsAll_iso (hs X hx).2 hxy⟩
  exact ⟨Z, hz, hxy.trans hyz.isomorphic⟩

/-! ### Polarized reduction on a fixed system -/

omit E g [Arith.MahlerCompact] in
private lemma pos (h : IntegralPolarized X target B) :
    (B.map zr * (X.T (.hod weilParam)).val.map Complex.re).PosDef := by
  obtain ⟨_, -, hp⟩ := h
  rw [RealPart.reMulL, RealPart.up]
  exact RealPart.pos hp.posDef

omit [Arith.MahlerCompact] in
lemma detects (hx : WithZ Q₀ X) (h : IntegralPolarized X target B) :
    Detects (E.marks X) B := by
  obtain ⟨_, -, hp⟩ := h
  intro x hn
  by_contra! hf
  let v := (zc) ∘ x
  have hv : v ≠ 0 := by
    intro he
    exact hn (funext fun i => Int.cast_eq_zero (α := ℂ) |>.mp (congrFun he i))
  let f : (n → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y => v ⬝ᵥ (B.map zc *ᵥ y)
      map_add' := by simp [mulVec_add]
      map_smul' := by simp [mulVec_smul] }
  apply (hp.pos hv).ne'
  rw [show star v = v by ext; simp [v]]
  exact E.marks_generate g hx (x := v) f.ker (fun i =>
    show v ⬝ᵥ (B.map zc *ᵥ ((E.marks X i).map zc *ᵥ v)) = 0 by
      rw [mulVec_mulVec]; unfold v; rw [← map_dot, hf, map_zero]) (X.T_mem_group _)

lemma finite_fiber (hx : WithZ Q₀ X) (target : ℤ → Sys K Unit) (d : ℕ) :
    FiniteUpTo PolarizedIso {x | x.1 = X ∧ IntegralPolarized x.1 target x.2 ∧
      x.2.det.natAbs ≤ d} := by
  by_cases h : ∃ B₀, IntegralPolarized X target B₀
  swap
  · exact ⟨∅, by simp, fun x hx => (h ⟨_, hx.1 ▸ hx.2.1⟩).elim⟩
  obtain ⟨B₀, hp⟩ := h
  obtain ⟨c, b, δ, hδ, hc⟩ := polar_control (E.marks X) (pos hp) d
  refine Reduction.finite (c := c) (b := b) (d := Real.sqrt d)
    (fun _ => E.marks X) Prod.snd hδ ?_ ?_
  · rintro x ⟨rfl, hp', hd⟩
    obtain ⟨_, hf, he⟩ := hp.relative hp'
    obtain ⟨D, rfl⟩ := RealPart.lift hf.rat
    refine hc _ D (pos hp') hd (E.detects g hx hp') ?_ ?_ (E.marks_comm g hx hf)
    · apply Matrix.map_injective (ι).injective
      dsimp only
      rwa [Matrix.map_mul, RealPart.up, RealPart.up]
    · rw [Commute, SemiconjBy, RealPart.reMulL, RealPart.reMulR, hf.comm]
  · exact fun x h y h' M ha hb =>
      ⟨M, by rw [h.1, h'.1]; exact E.marks_classify g hx hx ha, hb⟩

lemma finiteRank {Q : Pred K} (h : ∀ X : Sys K n, Q X → Q₀ X) :
    FiniteRank Q n := by
  have incl (X : Sys K n) (hx : WithZ Q X) : WithZ Q₀ X := ⟨h X hx.1, hx.2⟩
  have int := E.finite_integral g {X : Sys K n | WithZ Q X ∧ X.SplitsAll}
    (fun X hx => ⟨incl X hx.1, hx.2⟩)
  refine ⟨E.finite_rational g _ (fun X hx => ⟨h X hx.1, hx.2⟩), int, ?_⟩
  intro t d
  obtain ⟨s, hs, hs'⟩ := int
  refine FiniteUpTo.of_cover (fun _ _ _ => PolarizedIso.trans) _ ?_
    (fun i : ↥s => E.finite_fiber g (incl i (hs i i.prop).1) t d) ?_
  · exact fun i _ hx => ⟨by rw [hx.1]; exact (hs i i.prop).1, hx.2⟩
  · rintro x ⟨hx, hp, hd⟩
    obtain ⟨Y, hy, hi⟩ := hs' x.1 ⟨hx, hp.splits⟩
    obtain ⟨C, hp', he, hi'⟩ := hp.transport hi
    exact ⟨⟨Y, hy⟩, (Y, C), ⟨rfl, hp', he.trans_le hd⟩, hi'⟩

end Envelope

theorem GoodFiniteness.assemblyStep [Arith.MahlerCompact.{0}]
    (coef : CoefficientBound) (env : Envelopes) : GoodFiniteness := by
  intro k _ p g
  have u := g.universal coef env
  refine ⟨?_, u, fun ℓ S Θ N => (u ℓ S Θ N).periods⟩
  intro ℓ S Θ a _ _
  obtain ⟨V, hv, h⟩ := coef k p g ℓ S Θ (Fintype.card a)
  obtain ⟨E⟩ := env k _ (g.forT ℓ S) ℓ V hv
  exact E.finiteRank (g.forT ℓ S) (fun _ => h le_rfl)

end OAI.NumberTheory.Transcendence.MumfordTate.H
