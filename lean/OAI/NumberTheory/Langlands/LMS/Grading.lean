module

public import OAI.NumberTheory.Langlands.LMS.GradingDefs
public import OAI.NumberTheory.Langlands.LMSStable
public import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Grading

`proj` to first component, `rest` restriction to second component;
adjunction, graphic formulas for grading.

The argument works on any point between split bounds. In a complete
system such bounds always exist: shearing into another row gives an
upper witness there as a split component of a join (using closed
range of direct sum), dually for below.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

open scoped Ac
variable {C : Ac} [Tensor C] [Rows C] {A B D : Row C}

section

variable {t : Bool} (S : LMS C t) (h : A.Same B)

theorem sum_interval_right {x : S A} {y y' : S B} {z} (h₁ : S.sum h x y ≤ z)
    (h₂ : z ≤ S.sum h x y') : ∃ w, z = S.sum h x w := by
  have h₁' := S.act_mono (.sumComm h) h₁
  have h₂' := S.act_mono (.sumComm h) h₂
  rw [act_sumComm] at h₁' h₂'
  obtain ⟨w, hw⟩ := S.sum_interval _ h₁' h₂'
  exact ⟨w, S.act_injective (.sumComm h) (by rw [act_sumComm, hw])⟩

theorem exists_antilipschitz_sum :
    ∃ K, AntilipschitzWith K (fun p : S A × S B => S.sum h p.1 p.2) := by
  let m := min A.dim B.dim
  have hm : 0 < m := lt_min A.dim_pos B.dim_pos
  refine ⟨⟨√(h.sum.dim / m), by positivity⟩, AntilipschitzWith.of_le_mul_dist fun p q => ?_⟩
  change _ ≤ √(h.sum.dim / m) * _
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow,
    Real.sq_sqrt (div_nonneg h.sum.dim_pos.le hm.le), div_mul_eq_mul_div, le_div_iff₀' hm,
    dist_sum_sq, Prod.dist_eq]
  rcases max_choice (dist p.1 q.1) (dist p.2 q.2) with h₁ | h₁ <;> rw [h₁]
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg B.dim_pos.le (sq_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg A.dim_pos.le (sq_nonneg _)))

end

section

variable (S : LMS C) (h : A.Same B)

theorem isClosed_range_sum :
    IsClosed (Set.range (fun p : S A × S B => S.sum h p.1 p.2)) := by
  obtain ⟨K, hK⟩ := S.exists_antilipschitz_sum h
  exact hK.isClosed_range (S.lipschitz_sum h).uniformContinuous

theorem exists_stable_target (x : S A) (f : Mor A.obj B.obj) :
    ∃ y, S.Stable h x f y := by
  let F (p : S A) := S.act (.shear h f) (S.sum h p 0) ⊔ S.sum h p 0
  have H : ∀ p, F p ∈ Set.range (fun r : S A × S B => S.sum h r.1 r.2) := by
    refine (dense_isScalarBound (0 : S A)).induction ?_ ((S.isClosed_range_sum h).preimage ?_)
    · rintro p ⟨t, -, ht⟩
      have h₁ := ((S.stable_zero_zero h f).shift t).mono ht
        (le_sup_right (a := (0 : S B)))
      have h₂ : F p ≤ S.sum h p (0 ⊔ shift 0 t) :=
        sup_le ((S.shear_sum_le).mpr ⟨le_rfl, le_sup_left, h₁⟩)
          (S.sum_mono _ le_rfl le_sup_left)
      obtain ⟨w, hw⟩ := S.sum_interval_right h le_sup_right h₂
      exact ⟨(p, w), hw.symm⟩
    · have hc : Continuous (fun p => S.sum h p 0) :=
        (S.continuous_sum h).comp (continuous_id.prodMk continuous_const)
      let := BTMetric.topologicalLattice (S h.sum)
      exact ((S.continuous_act _).comp hc).sup hc
  obtain ⟨⟨p, q⟩, he⟩ := H x
  have hle : S.act (.shear h f) (S.sum h x 0) ≤ S.sum h p q :=
    le_sup_left.trans he.ge
  exact ⟨q, (S.shear_sum_le.mp hle).2.2⟩

theorem exists_stable_source (f : Mor A.obj B.obj) (y : S B) :
    ∃ x, S.Stable h x f y := by
  let F (q : S B) := S.act (.shear h f) (S.sum h 0 q) ⊓ S.sum h 0 q
  have H : ∀ q, F q ∈ Set.range (fun r : S A × S B => S.sum h r.1 r.2) := by
    refine (dense_isScalarBound (0 : S B)).induction ?_ ((S.isClosed_range_sum h).preimage ?_)
    · rintro q ⟨t, ht, -⟩
      have h₁ := ((S.stable_zero_zero h f).shift (-t)).mono
        (inf_le_right (a := (0 : S A))) ht
      have h₂ : S.sum h (0 ⊓ shift 0 (-t)) q ≤ F q :=
        le_inf (S.le_shear_sum.mpr ⟨inf_le_left, le_rfl, h₁⟩)
          (S.sum_mono _ inf_le_left le_rfl)
      obtain ⟨w, hw⟩ := S.sum_interval h h₂ inf_le_right
      exact ⟨(w, q), hw.symm⟩
    · have hc : Continuous (fun q => S.sum h 0 q) :=
        (S.continuous_sum h).comp (continuous_const.prodMk continuous_id)
      let := BTMetric.topologicalLattice (S h.sum)
      exact ((S.continuous_act _).comp hc).inf hc
  obtain ⟨⟨p, q⟩, he⟩ := H y
  have hle : S.sum h p q ≤ S.act (.shear h f) (S.sum h 0 y) :=
    he.le.trans inf_le_left
  exact ⟨p, (S.le_shear_sum.mp hle).2.2⟩

end

section

variable {t : Bool} (S : LMS C t) (h : A.Same B) {a x : S A} {b y : S B} {z : S h.sum}

/-- Grading formula for projection, between split bounds.
The first block of the lower bound and second block of the upper bound
define a "cut". Joining z with it yields only its projected part. -/
theorem sup_sum_cut (h₁ : S.sum h a y ≤ z) (h₂ : z ≤ S.sum h x b) :
    z ⊔ S.sum h a b = S.sum h (S.proj h z) b := by
  have ha := ((S.sum_le_sum h).mp (h₁.trans h₂)).1
  obtain ⟨p, hp⟩ := S.sum_interval h le_sup_right (sup_le h₂ (S.sum_mono h ha le_rfl))
  have hp' : IsLeast {p | ∃ q, z ≤ S.sum h p q} p := by
    refine ⟨⟨b, le_sup_left.trans hp.le⟩, ?_⟩
    rintro p' ⟨q, hz⟩
    have ha' := ((S.sum_le_sum h).mp (h₁.trans hz)).1
    have hle : S.sum h p b ≤ S.sum h p' (q ⊔ b) :=
      hp.ge.trans (sup_le (hz.trans (S.sum_mono _ le_rfl le_sup_left))
        (S.sum_mono _ ha' le_sup_right))
    exact ((S.sum_le_sum _).mp hle).1
  have he : p = S.proj h z := hp'.unique (Classical.epsilon_spec (p := IsLeast _) ⟨p, hp'⟩)
  rw [hp, he]

theorem inf_sum_cut (h₁ : S.sum h a y ≤ z) (h₂ : z ≤ S.sum h x b) :
    z ⊓ S.sum h a b = S.sum h a (S.rest h z) := by
  have hb := ((S.sum_le_sum h).mp (h₁.trans h₂)).2
  obtain ⟨q, hq⟩ := S.sum_interval_right h (le_inf h₁ (S.sum_mono h le_rfl hb)) inf_le_right
  have hq' : IsGreatest {q | ∃ p, S.sum h p q ≤ z} q := by
    refine ⟨⟨a, hq.ge.trans inf_le_left⟩, ?_⟩
    rintro q' ⟨p, hz⟩
    have hb' := ((S.sum_le_sum h).mp (hz.trans h₂)).2
    have hle : S.sum h (p ⊓ a) q' ≤ S.sum h a q :=
      (le_inf ((S.sum_mono _ inf_le_left le_rfl).trans hz)
        (S.sum_mono _ inf_le_right hb')).trans hq.le
    exact ((S.sum_le_sum _).mp hle).2
  have he : q = S.rest h z := hq'.unique (Classical.epsilon_spec (p := IsGreatest _) ⟨q, hq'⟩)
  rw [hq, he]

@[simp] theorem proj_sum (x : S A) (y : S B) : S.proj h (S.sum h x y) = x := by
  have H := S.sup_sum_cut h (le_refl (S.sum h x y)) le_rfl
  rw [sup_idem, sum_inj] at H
  exact H.1.symm

@[simp] theorem rest_sum (x : S A) (y : S B) : S.rest h (S.sum h x y) = y := by
  have H := S.inf_sum_cut h (le_refl (S.sum h x y)) le_rfl
  rw [inf_idem, sum_inj] at H
  exact H.2.symm

@[simp] theorem proj_zero : S.proj h 0 = 0 := by simpa using S.proj_sum h 0 0
@[simp] theorem rest_zero : S.rest h 0 = 0 := by simpa using S.rest_sum h 0 0

end

variable (S : LMS C) (h : A.Same B)

theorem exists_sum_ge (z : S h.sum) : ∃ x y, z ≤ S.sum h x y := by
  obtain ⟨x, hx⟩ := S.exists_stable_target h.left.symm z bip.fst
  obtain ⟨y, hy⟩ := S.exists_stable_target h.right.symm z bip.snd
  exact ⟨x, y, (S.le_sum _).mpr ⟨hx, hy⟩⟩

theorem exists_sum_le (z : S h.sum) : ∃ x y, S.sum h x y ≤ z := by
  obtain ⟨x, hx⟩ := S.exists_stable_source h.left bip.inl z
  obtain ⟨y, hy⟩ := S.exists_stable_source h.right bip.inr z
  exact ⟨x, y, (S.sum_le _).mpr ⟨hx, hy⟩⟩

theorem stable_proj (z : S h.sum) : S.Stable h.left.symm z bip.fst (S.proj h z) := by
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  exact ((S.le_sum h).mp (le_sup_left.trans (S.sup_sum_cut _ hy hx).le)).1

theorem stable_rest (z : S h.sum) : S.Stable h.right (S.rest h z) bip.inr z := by
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  exact ((S.sum_le h).mp ((S.inf_sum_cut _ hy hx).ge.trans inf_le_left)).2

variable {z : S h.sum}

theorem stable_from_proj (k : A.Same D) {f : Mor A.obj D.obj} {w} :
    S.Stable k (S.proj h z) f w ↔
    S.Stable (h.left.symm.trans k) z (bip.fst ≫ₐ f) w := by
  refine ⟨(S.stable_proj h z).seq, fun hz => ?_⟩
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  have hh (p : S A) (q : S B) :
      S.Stable (h.left.symm.trans k) (S.sum h p q) (bip.fst ≫ₐ f) w ↔ S.Stable k p f w := by
    rw [stable_from_sum]; simp
  rw [← hh _ b, ← S.sup_sum_cut _ hy hx, stable_sup_left, hh, ← hh a y]
  exact ⟨hz, hz.mono_left hy⟩

theorem stable_to_rest (k : D.Same B) {f : Mor D.obj B.obj} {w} :
    S.Stable k w f (S.rest h z) ↔
    S.Stable (k.trans h.right) w (f ≫ₐ bip.inr) z := by
  refine ⟨fun hw => hw.seq (S.stable_rest h z), fun hz => ?_⟩
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  have hh (p : S A) (q : S B) :
      S.Stable (k.trans h.right) w (f ≫ₐ bip.inr) (S.sum h p q) ↔ S.Stable k w f q := by
    rw [stable_to_sum]; simp
  rw [← hh a, ← S.inf_sum_cut _ hy hx, stable_inf_right, hh, ← hh x]
  exact ⟨hz, hz.mono_right hx⟩

theorem proj_le {x} : S.proj h z ≤ x ↔ S.Stable h.left.symm z bip.fst x := by
  rw [← stable_aid, stable_from_proj, Mor.seq_aid]

theorem le_rest {y} : y ≤ S.rest h z ↔ S.Stable h.right y bip.inr z := by
  rw [← stable_aid, stable_to_rest, Mor.aid_seq]

theorem proj_mono : Monotone (S.proj h) :=
  fun _ _ hz => (S.proj_le h).mpr ((S.stable_proj ..).mono_left hz)

theorem rest_mono : Monotone (S.rest h) :=
  fun _ _ hz => (S.le_rest h).mpr ((S.stable_rest ..).mono_right hz)

theorem proj_sup (z w : S h.sum) :
    S.proj h (z ⊔ w) = S.proj h z ⊔ S.proj h w :=
  eq_of_forall_ge_iff fun _ => by rw [proj_le, stable_sup_left, sup_le_iff, proj_le, proj_le]

theorem rest_inf (z w : S h.sum) :
    S.rest h (z ⊓ w) = S.rest h z ⊓ S.rest h w :=
  eq_of_forall_le_iff fun _ => by rw [le_rest, stable_inf_right, le_inf_iff, le_rest, le_rest]

theorem proj_shift (z : S h.sum) (t : ℝ) : S.proj h (shift z t) = shift (S.proj h z) t := by
  apply le_antisymm ((S.proj_le _).mpr ((S.stable_proj ..).shift t))
  rw [shift_le_iff, proj_le]
  simpa [shift_shift] using (S.stable_proj h (shift z t)).shift (-t)

theorem rest_shift (z : S h.sum) (t : ℝ) : S.rest h (shift z t) = shift (S.rest h z) t := by
  refine le_antisymm ?_ ((S.le_rest _).mpr ((S.stable_rest ..).shift t))
  rw [le_shift_iff, le_rest]
  simpa [shift_shift] using (S.stable_rest h (shift z t)).shift (-t)

theorem rk_grading (z : S h.sum) :
    A.dim * rk (S.proj h z) + B.dim * rk (S.rest h z) = h.sum.dim * rk z := by
  obtain ⟨a, y, hy⟩ := S.exists_sum_le h z
  obtain ⟨x, b, hx⟩ := S.exists_sum_ge h z
  have h₀ := congrArg (h.sum.dim * ·) (rk_sup_add_rk_inf z (S.sum h a b))
  simp only [mul_add, S.sup_sum_cut _ hy hx, S.inf_sum_cut _ hy hx, rk_sum] at h₀
  linarith

/-- Split version of grading. -/
noncomputable def gr (z : S h.sum) : S h.sum :=
  S.sum h (S.proj h z) (S.rest h z)

@[simp] theorem rk_gr (z : S h.sum) : rk (S.gr h z) = rk z :=
  mul_left_cancel₀ h.sum.dim_ne_zero ((S.rk_sum ..).trans (S.rk_grading ..))

theorem gr_mono : Monotone (S.gr h) :=
  fun _ _ hz => S.sum_mono _ (S.proj_mono _ hz) (S.rest_mono _ hz)

theorem gr_shift (z : S h.sum) (t : ℝ) : S.gr h (shift z t) = shift (S.gr h z) t := by
  rw [gr, proj_shift, rest_shift, sum_shift]; rfl

@[simp] theorem gr_sum (x : S A) (y : S B) : S.gr h (S.sum h x y) = S.sum h x y := by
  rw [gr, proj_sum, rest_sum]

@[simp] theorem gr_zero : S.gr h 0 = 0 := by simpa using S.gr_sum h 0 0

theorem gap_gr_le (z w : S h.sum) : gap (S.gr h z) (S.gr h w) ≤ gap z w := by
  rw [gap_eq, gap_eq, rk_gr, ← S.rk_gr h (z ⊔ w)]
  exact sub_le_sub_right
    (rk_mono (sup_le (S.gr_mono _ le_sup_left) (S.gr_mono _ le_sup_right))) _

theorem sqGap_gr_le (z w : S h.sum) : sqGap (S.gr h z) (S.gr h w) ≤ sqGap z w :=
  sqGap_le_of_gap_le fun _ _ => by rw [← gr_shift]; exact S.gap_gr_le ..

theorem dist_gr_le (z w : S h.sum) : dist (S.gr h z) (S.gr h w) ≤ dist z w := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, BTMetric.dist_sq, BTMetric.dist_sq]
  exact add_le_add (S.sqGap_gr_le ..) (S.sqGap_gr_le ..)

theorem lipschitz_gr : LipschitzWith 1 (S.gr h) :=
  LipschitzWith.of_dist_le_mul fun z w => by simpa using S.dist_gr_le h z w

theorem dist_grading_le (z w : S h.sum) :
    A.dim * dist (S.proj h z) (S.proj h w) ^ 2 +
      B.dim * dist (S.rest h z) (S.rest h w) ^ 2 ≤ h.sum.dim * dist z w ^ 2 :=
  (S.dist_sum_sq h ..).symm.le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (S.dist_gr_le h z w) _) h.sum.dim_pos.le)

theorem lipschitz_proj :
    LipschitzWith ⟨√(h.sum.dim / A.dim), by positivity⟩ (S.proj h) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  change _ ≤ √(h.sum.dim / A.dim) * _
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow,
    Real.sq_sqrt (div_nonneg h.sum.dim_pos.le A.dim_pos.le),
    div_mul_eq_mul_div, le_div_iff₀' A.dim_pos]
  exact (le_add_of_nonneg_right (mul_nonneg B.dim_pos.le (sq_nonneg _))).trans
    (S.dist_grading_le h z w)

theorem continuous_proj : Continuous (S.proj h) := (S.lipschitz_proj h).continuous

theorem lipschitz_rest :
    LipschitzWith ⟨√(h.sum.dim / B.dim), by positivity⟩ (S.rest h) := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  change _ ≤ √(h.sum.dim / B.dim) * _
  rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow,
    Real.sq_sqrt (div_nonneg h.sum.dim_pos.le B.dim_pos.le),
    div_mul_eq_mul_div, le_div_iff₀' B.dim_pos]
  exact (le_add_of_nonneg_left (mul_nonneg A.dim_pos.le (sq_nonneg _))).trans
    (S.dist_grading_le h z w)

theorem continuous_rest : Continuous (S.rest h) := (S.lipschitz_rest h).continuous

end OAI.NumberTheory.Langlands.LMS
