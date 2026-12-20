module
public import OAI.NumberTheory.ShaAV.Line.Seesaw

/-!
# Interpolation near all trivial fibers

Given a line on `X × Y`, trivialized along `{x₀} × Y`, we extend this section after
twisting high in the `X` direction, over an open of `Y` containing every point where
the restricted line on `X` is trivial.

1. At each trivial fiber, sections of high twists are restrictions of global sections
   (including a twist along `Y` as well). This uses generation by sections and homogeneous
   Nullstellensatz on `X`.
2. We express this liftability condition by interpolation at finitely many test points.
   This also allows deducing a uniform version by openness and monotonicity.
3. Over a common open, we interpolate, prescribing a given section value at `x₀`
   and zero at other test points. The results of FiberTests ensure injectivity of testing
   and regularity of the result.
-/

public section

open Filter

namespace SAV.PV.Line

variable {X Y : PV}

/-- Space of restrictions of global sections. -/
private noncomputable def restrictions (L : (X.prod Y).Line) (y : Y) : Submodule ℂ (X → ℂ) :=
  L.Γ.map (show (X.prod Y → ℂ) →ₗ[ℂ] (X → ℂ) from
    { toFun := fun f x => f (x, y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

private lemma restrictions_le (L : (X.prod Y).Line) (y : Y) :
    restrictions L y ≤ (row X Y y L).Γ := by
  rintro _ ⟨_, hf, rfl⟩
  exact row_mem hf y

private lemma isOpen_interpolates (L : (X.prod Y).Line) {a : Set X} (ha : a.Finite) :
    Y.IsOpen {y | Interpolates a (restrictions L y)} := by
  letI := Y.top
  apply isOpen_iff_mem_nhds.mpr
  intro b h
  choose u hu hne using fun i : a => (col X Y i L).exists_nz_frame b
  refine interpolation_persists ha (restrictions L) h u hne ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨fun y x => f (x, y), fun y => ⟨f, hf, rfl⟩, rfl,
    fun i => ((hu i).test (hne i b)).mp (hf (i, b)).col⟩

private lemma mul_restrictions {L M : (X.prod Y).Line} {y : Y} {f g : X → ℂ}
    (hf : f ∈ restrictions L y) (hg : g ∈ restrictions M y) :
    f * g ∈ restrictions (L * M) y := by
  obtain ⟨_, hf, rfl⟩ := hf
  obtain ⟨_, hg, rfl⟩ := hg
  exact ⟨_, mul_mem hf hg, rfl⟩

private lemma forms_le_restrictions (X Y : PV) (n : ℕ) (y : Y) :
    X.forms n ≤ restrictions ((X.prod Y).hyper ^ n) y := by
  intro f hf
  rw [prod_hyper, mul_pow, ← map_pow, ← map_pow]
  refine ⟨_, mul_mem (comp_mem (X.forms_le_Γ _ hf) (X.reg_fst Y))
    (comp_mem (pow_mem (Y.var_mem_Γ (Y.lead y)) n) (X.reg_snd Y)), ?_⟩
  funext x
  change f x * Y.coord y (Y.lead y) ^ n = _
  rw [coord_lead, one_pow, mul_one]

/-- With a trivialization `v` of the fiber line at `y`, consider restrictions divided
by `v`, so as to compare directly to forms. -/
private noncomputable def reduced (L : (X.prod Y).Line) (y : Y) (v : X → ℂ)
    (n : ℕ) : Submodule ℂ (X → ℂ) :=
  (restrictions ((X.prod Y).hyper ^ n * L) y).comap (LinearMap.mulRight ℂ v)

private lemma reduced_mul (L : (X.prod Y).Line) (y : Y) (v : X → ℂ) (m n : ℕ) :
    reduced L y v m * X.forms n ≤ reduced L y v (m+n) := by
  refine Submodule.mul_le.mpr fun f hf g hg => ?_
  change f * g * v ∈ restrictions ((X.prod Y).hyper ^ (m+n) * L) y
  rw [pow_add, mul_right_comm _ _ L, mul_right_comm f]
  exact mul_restrictions hf (forms_le_restrictions _ _ _ _ hg)

private lemma row_full_twist (L : (X.prod Y).Line) (y : Y) (n : ℕ) :
    row X Y y ((X.prod Y).hyper ^ n * L) = X.hyper ^ n * row X Y y L := by
  unfold row
  rw [map_mul, map_pow, pull_prod_hyper_left]

section reduced
variable {L : (X.prod Y).Line} {y : Y} {v : X → ℂ} (hv : (row X Y y L).Unit v)
include hv

private lemma reduced_le {n : ℕ} :
    reduced L y v n ≤ (X.hyper ^ n).Γ := by
  intro f hf
  rw [← hv.mul_mem_iff, ← row_full_twist L y n]
  exact restrictions_le _ _ hf

private lemma div_reduced {n : ℕ} {f : X → ℂ}
    (hf : f ∈ restrictions ((X.prod Y).hyper ^ n * L) y) :
    f / v ∈ reduced L y v n := by
  change f / v * v ∈ restrictions ((X.prod Y).hyper ^ n * L) y
  rw [show f / v * v = f from funext fun x => div_mul_cancel₀ _ (hv.ne x)]
  exact hf

private lemma eventually_lift :
    ∀ᶠ n : ℕ in atTop, X.forms n ≤ reduced L y v n := by
  refine X.eventually_forms_le _ (reduced_mul L y v) ?_
  obtain ⟨n, hΓ, hg⟩ := (X.eventually_Γ_eq.and L.eventually_generated).exists
  intro x
  obtain ⟨f, hf, hfx⟩ := hg (x, y)
  have hmem := div_reduced hv (n := n) ⟨f, hf, rfl⟩
  exact ⟨n, _, hmem, hΓ.le (reduced_le hv hmem), div_ne_zero hfx (hv.ne x)⟩

private lemma lift_iff {a : Set X} {n : ℕ}
    (hd : Detects a (X.forms n)) (hi : Interpolates a (X.forms n))
    (hΓ : (X.hyper ^ n).Γ = X.forms n) :
    X.forms n ≤ reduced L y v n ↔
    Interpolates a (restrictions ((X.prod Y).hyper ^ n * L) y) := by
  constructor
  · intro h
    exact (hi.mono h).transport hv.ne (fun _ hf => hf)
  · intro h
    refine hd.le ?_ ((reduced_le hv).trans hΓ.le)
    exact h.transport hv.inv.ne fun _ hf => by
      rw [← div_eq_mul_inv]
      exact div_reduced hv hf

omit hv in
private lemma lift_mono {m n : ℕ} (hmn : m ≤ n)
    (h : X.forms m ≤ reduced L y v m) :
    X.forms n ≤ reduced L y v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [← X.forms_mul]
  exact Submodule.mul_le.mpr fun _ hf _ hg =>
    reduced_mul L y v m k (Submodule.mul_mem_mul (h hf) hg)

end reduced

private lemma test_exists (X : PV) (x₀ : X) (n : ℕ) :
    ∃ a : Set X, a.Finite ∧ x₀ ∈ a ∧
      Detects a (X.forms n) ∧ Interpolates a (X.forms n) := by
  refine exists_tests _ x₀ ⟨X.var (X.lead x₀) ^ n, ?_, pow_ne_zero n (X.var_lead_ne x₀)⟩
  simpa only [one_mul] using X.pow_mem (X.var_mem _) n

private lemma eventually_lift_all (L : (X.prod Y).Line) (x₀ : X) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ {y | X.cls (row X Y y L) = 1},
      ∀ v, (row X Y y L).Unit v → X.forms n ≤ reduced L y v n := by
  letI := Y.top
  haveI := Y.noetherian
  apply uniform_tail (TopologicalSpace.NoetherianSpace.isCompact _)
  intro y hy
  obtain ⟨v, hv⟩ := cls_eq_one_iff.mp hy
  obtain ⟨n, hΓ, hn⟩ := (X.eventually_Γ_eq.and (eventually_lift hv)).exists
  obtain ⟨a, ha, -, hd, hi⟩ := test_exists X x₀ n
  have hopen := isOpen_interpolates ((X.prod Y).hyper ^ n * L) ha
  have hy' := (lift_iff hv hd hi hΓ).mp hn
  refine ⟨n, ?_⟩
  filter_upwards [hopen.mem_nhds hy'] with z hz
  intro _ m hm w hw
  exact lift_mono hm ((lift_iff hw hd hi hΓ).mpr hz)

private lemma common_open (L : (X.prod Y).Line) (x₀ : X) :
    ∃ (M : X.Line) (a : Set X), x₀ ∈ a ∧
      ∃ U : Set Y, Y.IsOpen U ∧ {y | X.cls (row X Y y L) = 1} ⊆ U ∧
        ∀ y ∈ U,
          Detects a (row X Y y (constFam X Y M * L)).Γ ∧
          Interpolates a (row X Y y (constFam X Y M * L)).Γ := by
  letI := Y.top
  obtain ⟨n, hΓ, hn⟩ := (X.eventually_Γ_eq.and (eventually_lift_all L x₀)).exists
  obtain ⟨a, ha, ha₀, hd, hi⟩ := test_exists X x₀ n
  let N := (X.prod Y).hyper ^ n * L
  refine ⟨X.hyper ^ n, a, ha₀, _,
    (N.isOpen_detects a).inter (isOpen_interpolates N ha), ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv⟩ := cls_eq_one_iff.mp hy
    refine ⟨?_, (lift_iff hv hd hi hΓ).mp (hn y hy v hv)⟩
    change Detects a (row X Y y ((X.prod Y).hyper ^ n * L)).Γ
    rw [row_full_twist]
    rw [← hΓ] at hd
    refine hd.transport hv.ne fun _ hf => ?_
    have h := div_mem hf hv.mem hv.ne
    rwa [mul_div_cancel_right] at h
  · rintro y ⟨hd', hi'⟩
    rw [map_mul, row_constFam, ← row_full_twist]
    exact ⟨hd', Interpolates.mono hi' (restrictions_le _ _)⟩

/-- Extend a section from one column, after twisting in the `X` direction and
working over an open neighborhood of the locus of trivial rows. -/
theorem extend_column (L : (X.prod Y).Line) (x₀ : X)
    {u : Y → ℂ} (hu : u ∈ (col X Y x₀ L).Γ) :
    ∃ (M : X.Line) (s : X.prod Y → ℂ) (U : Set Y), Y.IsOpen U ∧
      {y | X.cls (row X Y y L) = 1} ⊆ U ∧
      (∀ y ∈ U, s (x₀, y) = u y) ∧
      ∀ y ∈ U, ∀ x, (constFam X Y M * L).RegAt (x, y) s := by
  classical
  letI := Y.top
  obtain ⟨M, a, ha₀, U, hopen, hsub, hU⟩ := common_open L x₀
  have select (y : Y) : ∃ f ∈ (row X Y y (constFam X Y M * L)).Γ,
      y ∈ U → ∀ x ∈ a, f x = if x = x₀ then u y else 0 := by
    by_cases hy : y ∈ U
    · obtain ⟨f, hf, he⟩ := (hU y hy).2 fun x => if x.val = x₀ then u y else 0
      exact ⟨f, hf, fun _ x hx => he ⟨x, hx⟩⟩
    · exact ⟨0, Submodule.zero_mem _, fun h => (hy h).elim⟩
  choose f hf he using select
  refine ⟨M, fun p => f p.2 p.1, U, hopen, hsub,
    fun y hy => (he y hy x₀ ha₀).trans (if_pos rfl), ?_⟩
  intro y hy
  refine regular_of_detects (hU y hy).1 _ hf ?_
  intro x hx
  rw [map_mul, col_constFam, one_mul]
  by_cases h : x = x₀
  · subst x
    apply (hu y).congr
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact ((he z hz x₀ hx).trans (if_pos rfl)).symm
  · apply (RegAt.zero _ y).congr
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact ((he z hz x hx).trans (if_neg h)).symm

end SAV.PV.Line
