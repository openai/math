module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction.Track

/-!
# Signed reductions preserve height and reflect separation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction

open _root_.Filter

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime]

/-- Height cost facts, for one plus logarithmic height. -/
class FeeFacts : Prop where
  zero (p : ℕ) [Fact p.Prime] : weilHeight (0 : QpBar p) = 0
  nonneg {p : ℕ} [Fact p.Prime] (x : QpBar p) : 0 ≤ weilHeight x
  step {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ (QpBar p))
    (he : FiniteDimensional ℚ E) {x y s} (hx : x ∈ E) (hy : y ∈ E)
    (hs : s = 1 ∨ s = -1) :
    1 + weilHeight (s*x + y) ≤ (1+weilHeight x) + (1+weilHeight y)

namespace Track

open Real

private lemma step_mem {E : IntermediateField ℚ (QpBar p)}
    {x y s} (hx : x ∈ E) (hy : y ∈ E) (hs : s = 1 ∨ s = -1) : s*x + y ∈ E :=
  E.add_mem (E.mul_mem (hs.elim (by rintro rfl; exact E.one_mem)
    (by rintro rfl; exact E.neg_mem E.one_mem)) hx) hy

variable {a : Track p F} {b : Track p K} {q : Nat.Primes}
  {E : IntermediateField ℚ (QpBar p)}

lemma Feeds.den (h : a.Feeds b) (d : BoundedDen a.f (a.test primeDensity)) :
    BoundedDen b.f (b.test primeDensity) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,pos,d⟩ := d
  refine ⟨m,pos, (test_iff _).mpr ?_⟩
  filter_upwards [(test_iff _).mp d, (test_iff _).mp (b.thin h)] with q hd hh v hv rfl
  have g := hh v hv rfl
  clear hh h
  generalize b.f v = x at *
  induction g with
  | zero => rw [mul_zero]; exact isIntegral_zero
  | step u hu e s hs tail ih =>
    rw [mul_add,mul_left_comm _ s]
    exact ((show IsIntegral ℤ s by
      rcases hs with rfl|rfl
      · exact isIntegral_one
      · exact isIntegral_one.neg).mul (hd u hu e)).add ih

variable [FeeFacts]

private lemma Mix.approx (he : FiniteDimensional ℚ E)
    {ε D L : ℝ} (eps : 0 ≤ ε) (hn : 0 ≤ D) (hd : D ≤ L)
    (good : ∀ v ∈ a.S, v.p = q → ∃ y ∈ E, D * (1+weilHeight y) ≤ L ∧ ‖a.f v-y‖ ≤ ε)
    {n x} (h : a.Mix q n x) :
    ∃ y ∈ E, D * (1+weilHeight y) ≤ (n+1 : ℝ)*L ∧ ‖x-y‖ ≤ ε := by
  induction h with
  | zero n =>
    refine ⟨0,E.zero_mem,?_,by simpa⟩
    rw [FeeFacts.zero,add_zero,mul_one]
    exact hd.trans (le_mul_of_one_le_left (hn.trans hd) (by simp))
  | @step n x v hv e s hs tail ih =>
    obtain ⟨y,hy,by',ey⟩ := ih
    obtain ⟨z,hz,bz,ez⟩ := good v hv e
    refine ⟨s*z+y,step_mem hz hy hs,?_,?_⟩
    · refine (mul_le_mul_of_nonneg_left (FeeFacts.step _ he hz hy hs) hn).trans ?_
      rw [mul_add]
      apply (add_le_add bz by').trans
      push_cast
      linarith
    · rw [show _ - _ = s*(a.f v-z)+(x-y) by ring]
      apply (IsUltrametricDist.norm_add_le_max ..).trans
      rw [norm_mul,show ‖s‖ = 1 by rcases hs with rfl|rfl <;> simp, one_mul]
      exact max_le ez ey

lemma Feeds.height (h : a.Feeds b) {l} (le : l ≤ cofinite)
    (hgt : HeightCondition a.f (a.test l)) : HeightCondition b.f (b.test l) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨E,he,A,ha⟩ := hgt
  let B := |A|+1
  refine ⟨E,he,(n+1 : ℝ)*B,(test_iff _).mpr ?_⟩
  have large : ∀ᶠ q : Nat.Primes in cofinite, exp 1 < (q.val : ℝ) := by
    simpa [eventually_cofinite] using finite_primes_le (exp 1)
  filter_upwards [(test_iff _).mp ha, le ((test_iff _).mp h), le large]
    with q ha' hb lq v hv rfl
  have log1 : 1 ≤ log v.p.val :=
    (le_log_iff_exp_le ((exp_pos _).trans lq)).mpr lq.le
  have nn : 0 ≤ log v.p.val := zero_le_one.trans log1
  have lo : 1 ≤ B * log v.p.val :=
    one_le_mul_of_one_le_of_one_le (by simp [B]) log1
  obtain ⟨y,hy,bd,eq⟩ := Mix.approx he (ε:=0) le_rfl zero_le_one lo (by
    intro u hu e
    obtain ⟨mem,bd⟩ := ha' u hu e
    rw [a.degree u hu,e] at bd
    refine ⟨_,mem,?_,by simp⟩
    rw [one_mul,show B=1+|A| by rw [add_comm],add_mul,one_mul]
    exact add_le_add log1 (bd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) nn))) (hb v hv rfl)
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp eq),b.degree v hv,mul_assoc]
  exact ⟨hy,by linarith⟩

private lemma Mix.far (he : FiniteDimensional ℚ E)
    {n : ℕ} {x} (h : a.Mix q n x)
    {B A X : ℝ} (pos : 0 < X) (hd : Module.finrank ℚ E ≤ A * log X)
    (far : Far x E X ((n+1 : ℝ)*A) B) :
    ∃ u ∈ a.S, u.p = q ∧ Far (a.f u) E X A (B*(n+1 : ℝ)) := by
  by_contra! g
  obtain ⟨y,hy,bd,near⟩ := Mix.approx he (rpow_nonneg pos.le (-(B*(n+1 : ℝ))*A))
    (Nat.cast_nonneg _) hd (by
      intro v hv e
      specialize g v hv e
      unfold Far at g
      push Not at g
      exact g) h
  rw [←mul_assoc] at bd
  rw [neg_mul_eq_neg_mul,mul_assoc] at near
  exact (far _ hy bd).not_ge near

private lemma Mix.far_general (he : FiniteDimensional ℚ E)
    {n : ℕ} {B A X : ℝ} (pos : 0 < X) (big : 1 ≤ A * log X) :
    ∃ D : IntermediateField ℚ (QpBar p), FiniteDimensional ℚ D ∧
      ∀ (q : Nat.Primes) x, a.Mix q n x →
        Far x D X ((n+1 : ℝ)*A) B →
        ∃ u ∈ a.S, u.p = q ∧ Far (a.f u) E X A (B*(n+1 : ℝ)) := by
  rcases le_or_gt (Module.finrank ℚ E : ℝ) (A * log X) with low|high
  · exact ⟨E,he,fun _ _ h => h.far he pos low⟩
  have fin : FiniteDimensional ℚ (⊥ : IntermediateField ℚ (QpBar p)) := inferInstance
  refine ⟨⊥,fin,?_⟩
  intro q x h hx
  obtain ⟨u,hu,e,-⟩ := h.far fin pos (by simpa [IntermediateField.finrank_bot]) hx
  refine ⟨u,hu,e,fun y _ cheap => ?_⟩
  exact absurd ((le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_right (FeeFacts.nonneg y))).trans cheap) high.not_ge

omit [FeeFacts] in
private lemma big_mix (h : a.Feeds b) :
    ∃ n : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ v ∈ b.S, X ≤ v.p.val → a.Mix v.p n (b.f v) := by
  obtain ⟨n,h⟩ := h
  rw [test_cofinite,eventually_inf_principal,eventually_cofinite] at h
  obtain ⟨M,hi⟩ := (h.image fun v => (v.p.val : ℝ)).bddAbove
  refine ⟨n,?_⟩
  filter_upwards [eventually_gt_atTop M] with X gt v hv lo
  by_contra bad
  exact gt.not_ge (lo.trans (hi ⟨v,fun ok => bad (ok hv),rfl⟩))

lemma Feeds.separated (h : a.Feeds b) (g : b.Separated) : a.Separated := by
  obtain ⟨C,c,B,bpos,δ,d,g⟩ := g
  obtain ⟨n,mix⟩ := big_mix h
  have ge : 1 ≤ (n+1 : ℝ) := by simp
  refine ⟨C,c,B*(n+1 : ℝ),by positivity,δ,d,?_⟩
  intro A ha
  filter_upwards [mix, g _ (one_le_mul_of_one_le_of_one_le ge ha),
    eventually_ge_atTop (exp 1)] with X hm hg lo E he
  have pos := (exp_pos _).trans_le lo
  obtain ⟨D,fin,tr⟩ := Mix.far_general (a:=a) (n:=n) (B:=B) he pos
    (one_le_mul_of_one_le_of_one_le ha ((le_log_iff_exp_le pos).mpr lo))
  refine (hg D fin).trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_))
  · rintro q ⟨rng,v,hv,rfl,far⟩
    exact ⟨rng,tr _ _ (hm _ hv rng.1) far⟩
  · exact (finite_primes_le (C*X)).subset fun _ hq => hq.1.2

variable {M : Type} [Field M] [NumberField M]

lemma Feeds.signal [PeriodRings] (h : a.Feeds b) {X : FRep (QpBar p) (AbsGal M)}
    (s : Signal b X) : Signal a X where
  geom height := s.geom (h.height primeDensity_le_cofinite height)
  eff height d := s.eff (h.height primeDensity_le_cofinite height) (h.den d)
  far ng := h.separated (s.far ng)

end Track

variable {M : Type} [Field M] [NumberField M]

lemma Signal.transfer [PeriodRings] {a : Track p F}
    {X : FRep (QpBar p) (AbsGal K)} {Y : FRep (QpBar p) (AbsGal M)}
    (s : Signal a X)
    (g : X.Geometric → Y.Geometric)
    (eff : X.Geometric → X.Effective → Y.Effective) :
    Signal a Y where
  geom h := g (s.geom h)
  eff h d := eff (s.geom h) (s.eff h d)
  far ng := s.far (mt g ng)

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Reduction
