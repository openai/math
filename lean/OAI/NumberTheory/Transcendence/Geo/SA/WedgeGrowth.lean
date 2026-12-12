module

public import OAI.Analysis.WedgeFilter
public import OAI.NumberTheory.Transcendence.Geo.SA.Points
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots

/-!
# Polynomial growth on complex wedges

A semialgebraic predicate of meromorphic coordinates is eventually decided
in a wedge around a generic direction. Semialgebraic functions of those
coordinates admit polynomial bounds on the same wedges. In particular,
one member of a finite semialgebraic cover supplies such a bound on some
nonzero wedge.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.SA

open Filter Topology Set OAI.Analysis

variable {ι : Type} {x : ℂ → ι → ℝ}

private lemma rayMeromorphic_eval (hx : ∀ i, RayMeromorphic (fun z => x z i)) (p : MvPolynomial ι ℝ) :
    RayMeromorphic (fun z => MvPolynomial.eval (x z) p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact rayMeromorphic_const _
  | add _ _ a b =>
    simp only [map_add]
    exact ⟨(a.eventually_continuousAt.and b.eventually_continuousAt).mono (fun _ h => h.1.add h.2), fun c => (a.meromorphicAt_ray c).add (b.meromorphicAt_ray c)⟩
  | mul_X _ i a =>
    simp only [map_mul, MvPolynomial.eval_X]
    have b := hx i
    exact ⟨(a.eventually_continuousAt.and b.eventually_continuousAt).mono (fun _ h => h.1.mul h.2), fun c => (a.meromorphicAt_ray c).mul (b.meromorphicAt_ray c)⟩

private lemma eventually_wedge_decides_qf (hx : ∀ i, RayMeromorphic (fun z => x z i))
    {p : (ι → ℝ) → Prop} (hp : SA.QF (RingHom.id ℝ) p) :
    ∀ᶠ b in residual ℂ, WedgeEventuallyDecides (fun z => p (x z)) b := by
  induction hp with
  | pos f => exact eventually_wedge_decides_pos (rayMeromorphic_eval hx f)
  | and _ _ a b =>
    filter_upwards [a, b] with c h k
    rcases h with h|h
    · rcases k with k|k
      · exact .inl (h.and k)
      · exact .inr (k.mono fun _ hk t => hk t.2)
    · exact .inr (h.mono fun _ hk t => hk t.1)
  | not _ a =>
    exact a.mono fun _ h => h.elim (fun t => .inr (t.mono fun _ s e => e s)) Or.inl

private lemma eventually_exists_uniform_wedge_ratio_bound {j : Type} [Fintype j] {f g : j → ℂ → ℝ}
    (hf : ∀ i, RayMeromorphic (f i)) (hg : ∀ i, RayMeromorphic (g i)) :
    ∀ᶠ b in residual ℂ, ∃ n, ∀ᶠ z in wedgeFilter b, ∀ i, z ∈ ratioBoundSet (f i) (g i) n := by
  filter_upwards [eventually_all.mpr (fun i => eventually_exists_wedge_ratio_bound (hf i) (hg i))] with b h
  choose n hn using h
  refine ⟨Finset.univ.sup n, eventually_all.mpr (fun i => ?_)⟩
  have ev : ∀ᶠ z in wedgeFilter b, ‖z‖ < 1 :=
    wedgeFilter_le_nhds ((continuousAt_id.norm).eventually (gt_mem_nhds (by simp)))
  filter_upwards [hn i, ev] with z hz e
  exact hz.imp_right (le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg _) e.le (Finset.le_sup (f := n) (Finset.mem_univ i)))
    (norm_nonneg _)))

variable [SA.QE] {k : Set ℝ}

private lemma eventually_wedge_growth_real (hx : ∀ i, RayMeromorphic (fun z => x z i))
    {f : (ι → ℝ) → ℝ} (hf : SA k f) :
    ∀ᶠ b in residual ℂ, ∃ n : ℕ, ∀ᶠ z in wedgeFilter b, ‖z‖ ^ n * ‖f (x z)‖ ≤ 2 := by
  have s : SA k (fun a : (univ : Set (ι → ℝ)) => f a.val) := by sadef
  obtain ⟨S, hS⟩ := s.polynomial_tests (RingHom.id ℝ) (fun x _ => ⟨x, rfl⟩)
  let J := Σ p : S, Fin (p.val.natDegree + 1)
  let a (i : J) z := ((i.fst.val.map (MvPolynomial.eval (x z))).coeff i.snd)
  have ha i : RayMeromorphic (a i) := by
    unfold a
    simp_rw [Polynomial.coeff_map]
    exact rayMeromorphic_eval hx _
  filter_upwards [eventually_ne_zero_residual, eventually_exists_uniform_wedge_ratio_bound (fun i : J × J => ha i.1) (fun i => ha i.2)]
    with b hb h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  filter_upwards [hn, wedgeFilter_le_nhdsNE hb self_mem_nhdsWithin] with z h hz
  obtain ⟨p, hp, hne, r⟩ := hS ⟨x z, trivial⟩
  let q := p.map (MvPolynomial.eval (x z))
  have root : q.IsRoot (f (x z)) := (Polynomial.eval_map ..).trans r
  have e : 0 < ‖z‖ ^ n := pow_pos (norm_pos_iff.mpr hz) _
  rw [← le_inv_mul_iff₀ e, mul_comm _ 2]
  refine OAI.NumberTheory.Transcendence.Arith.norm_root_le hne root fun i => ?_
  change ‖q.coeff i‖ ≤ _ * ‖q.leadingCoeff‖
  rw [le_inv_mul_iff₀ e]
  rcases le_or_gt i q.natDegree with hi|hi
  · have dq : q.natDegree < p.natDegree + 1 :=
      Nat.lt_succ_of_le Polynomial.natDegree_map_le
    exact (h (⟨⟨p, hp⟩, i, lt_of_le_of_lt hi dq⟩, ⟨⟨p, hp⟩, _, dq⟩)).resolve_left
      (show q.leadingCoeff ≠ 0 from Polynomial.leadingCoeff_ne_zero.mpr hne)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, norm_zero, mul_zero]
    exact norm_nonneg _

omit [SA.QE] in
private lemma rayMeromorphic_comp {f : ℂ → ℂ} (hf : MeromorphicAt f 0) (L : ℂ →L[ℝ] ℝ) :
    RayMeromorphic (L ∘ f) := by
  refine ⟨hf.eventually_analyticAt.mono
    (fun _ h => L.continuous.continuousAt.comp h.continuousAt), fun b => ?_⟩
  have m : MeromorphicAt (f ∘ (fun t : ℝ => t • b)) 0 :=
    MeromorphicAt.comp_analyticAt (by simpa using hf)
      (analyticAt_id.smul analyticAt_const)
  obtain ⟨n, h⟩ := m
  refine ⟨n, ?_⟩
  simpa only [Function.comp_def, map_smul] using (L.analyticAt _).comp h

private def ofRealCoordinates (v : (ι ⊕ ι) → ℝ) (i : ι) : ℂ := ⟨v (.inl i), v (.inr i)⟩

omit [SA.QE] in
private lemma semialgebraic_ofRealCoordinates : SA k (ofRealCoordinates (ι := ι)) := by unfold ofRealCoordinates; sadef

private def toRealCoordinates (v : ι → ℂ) : (ι ⊕ ι) → ℝ := Sum.elim (fun i => (v i).re) (fun i => (v i).im)

variable {y : ℂ → ι → ℂ}

omit [SA.QE] in
private lemma rayMeromorphic_realCoordinates (hy : ∀ i, MeromorphicAt (fun z => y z i) 0) :
    ∀ j, RayMeromorphic (fun z => toRealCoordinates (y z) j) := by
  rintro (i|i)
  · exact rayMeromorphic_comp (hy i) Complex.reCLM
  · exact rayMeromorphic_comp (hy i) Complex.imCLM

/-- A semialgebraic predicate of meromorphic coordinates is eventually decided on generic wedges. -/
public theorem eventually_wedge_decides (hy : ∀ i, MeromorphicAt (fun z => y z i) 0)
    {p : (ι → ℂ) → Prop} (hp : SA k p) :
    ∀ᶠ b in residual ℂ, WedgeEventuallyDecides (fun z => p (y z)) b :=
  eventually_wedge_decides_qf (rayMeromorphic_realCoordinates hy) ((hp.comp semialgebraic_ofRealCoordinates).qf_of_mem (fun x _ => ⟨x, rfl⟩))

/-- A semialgebraic function of meromorphic coordinates has polynomial growth on generic wedges. -/
public theorem eventually_wedge_growth (hy : ∀ i, MeromorphicAt (fun z => y z i) 0)
    {f : (ι → ℂ) → ℝ} (hf : SA k f) :
    ∀ᶠ b in residual ℂ, ∃ n : ℕ, ∀ᶠ z in wedgeFilter b, ‖z‖ ^ n * ‖f (y z)‖ ≤ 2 :=
  eventually_wedge_growth_real (rayMeromorphic_realCoordinates hy) (hf.comp semialgebraic_ofRealCoordinates)

/-- On some wedge, one fixed member of any given finite
semialgebraic cover works, with polynomial bound on its given semialgebraic
function. -/
public theorem exists_wedge_growth_of_finite_cover (hy : ∀ i, MeromorphicAt (fun z => y z i) 0)
    {j : Type} [Finite j] {p : j → (ι → ℂ) → Prop} {f : j → (ι → ℂ) → ℝ}
    (hp : ∀ i, SA k (p i)) (hf : ∀ i, SA k (f i))
    (cov : ∀ᶠ z in 𝓝[≠] 0, ∃ i, p i (y z)) :
    ∃ b ≠ 0, ∃ (i : j) (n : ℕ), ∀ᶠ z in wedgeFilter b, p i (y z) ∧ ‖z‖ ^ n * ‖f i (y z)‖ ≤ 2 := by
  obtain ⟨b, hb, h⟩ := (dense_of_mem_residual (eventually_ne_zero_residual.and
    (eventually_all.mpr (fun i => (eventually_wedge_decides hy (hp i)).and (eventually_wedge_growth hy (hf i)))))).nonempty
  obtain ⟨i, hi⟩ := frequently_exists.mp (cov.filter_mono (wedgeFilter_le_nhdsNE hb)).frequently
  obtain ⟨s, n, g⟩ := h i
  exact ⟨b, hb, i, n, (s.resolve_right hi).and g⟩

end OAI.NumberTheory.Transcendence.Geo.SA
