module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Line test for rational expressions

Suppose a holomorphic map y from a polydisk to projective space is rational
on each line through the origin; then it is rational. Here "rational" is
relative to an algebra A of holomorphic germs which is at most countably
spanned, and contains the coordinate germs. Proof: write possible expressions
as CC-linear combinations of the generators. If no expression works
globally, any fixed finite tuple can only yield representations in a meagre
set of directions. Indeed eliminate any generator using a nonzero Taylor
coefficient polynomial of its relation, losing the zero locus of that
polynomial. Details in `worksMeagre`.

Independent of the rest of Borel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Borel

open Filter Topology

variable {d ι : Type} [Fintype d] [Finite ι] {A : Type} [CommRing A] [Algebra ℂ A]

local notation "E" => d → ℂ

/-- The vectors have vanishing wedge. -/
def Collinear (x y : ι → ℂ) : Prop :=
  ∀ i j, x i * y j = x j * y i

/-- A germ expression for y (denominators not identically zero). -/
def Works (y : E → ι → ℂ) (F : Filter E) (g : E → ι → ℂ) : Prop :=
  (∀ᶠ z in F, Collinear (y z) (g z)) ∧ ∃ᶠ z in F, g z ≠ 0
omit [Fintype d] [Finite ι] in
private theorem Works.transfer {y : E → ι → ℂ} {F : Filter E} {g g' : E → ι → ℂ}
    (hg : Works y F g) (h : ∀ᶠ z in F, ∃ a : ℂ, a ≠ 0 ∧ g' z = a • g z) : Works y F g' := by
  refine ⟨?_, (hg.2.and_eventually h).mono ?_⟩
  · filter_upwards [hg.1, h] with z hz hz'
    obtain ⟨a, -, ha⟩ := hz'
    rw [ha]
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hz i j, mul_left_comm]
  · rintro z ⟨hz, a, ha, hza⟩
    rw [hza]
    exact smul_ne_zero ha hz

/-- Approach on a line. -/
def radial (v : E) : Filter E :=
  map (fun t : ℂ => t • v) (𝓝[≠] 0)

omit [Fintype d] in
theorem radial_le (v : E) : radial v ≤ 𝓝 0 := by
  have h := ((tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (id : ℂ → ℂ) (𝓝[≠] 0) _).smul_const v)
  rw [zero_smul] at h
  exact h

private theorem has_degree {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (h : HasFPowerSeriesAt f p 0) (hf : ¬f =ᶠ[𝓝 0] 0) :
    ∃ n v, p n (fun _ => v) ≠ 0 := by
  by_contra! hzero
  apply hf
  filter_upwards [h.eventually_hasSum] with v hv
  simpa [hzero] using hv.tsum_eq.symm
private theorem meagre_poly {n} (p : E [×n]→L[ℂ] ℂ)
    {v : E} (hv : p (fun _ => v) ≠ 0) : IsMeagre {w | p (fun _ => w) = 0} := by
  let f (w : E) := p (fun _ => w)
  have ha (w : E) : AnalyticAt ℂ f w :=
    let u : E →L[ℂ] Fin n → E := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ E
    p.analyticAt.comp (u.analyticAt w)
  have hc : IsClosed {w | f w = 0} :=
    isClosed_eq (continuous_iff_continuousAt.2 fun w => (ha w).continuousAt) continuous_const
  apply IsNowhereDense.isMeagre
  unfold IsNowhereDense
  rw [hc.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro w hw
  have h : f = 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun u _ => ha u)
    (fun _ _ => analyticAt_const) (z₀ := w) (mem_interior_iff_mem_nhds.mp hw)
  exact hv (congrFun h v)
private theorem radial_zero {f : E → ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (h : HasFPowerSeriesAt f p 0) {v : E} (hf : f =ᶠ[radial v] 0) (n : ℕ) :
    p n (fun _ => v) = 0 := by
  let u := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have h' : HasFPowerSeriesAt (f ∘ u) (p.compContinuousLinearMap u) 0 :=
    .compContinuousLinearMap (by rwa [map_zero])
  have hz : f ∘ u =ᶠ[𝓝[≠] 0] 0 := hf
  have hc := tendsto_nhds_unique_of_eventuallyEq
    (h'.continuousAt.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hz
  have he : f ∘ u =ᶠ[𝓝 0] 0 := by
    filter_upwards [eventually_nhdsWithin_iff.1 hz] with z h
    by_cases e : z = 0
    · exact e.symm ▸ hc
    · exact h e
  have hp := h'.congr he
  have he' := hp.const_smul (c := (0 : ℂ))
  rw [zero_smul, zero_smul] at he'
  have hh := hp.eq_formalMultilinearSeries he'
  have : p n (fun _ => (1 : ℂ) • v) = 0 :=
    congrArg (fun (P : FormalMultilinearSeries ℂ ℂ ℂ) => P n (fun _ => 1)) hh
  simpa using this

private theorem radial_sum {m : ℕ} {f : Fin (m+1) → E → ℂ}
    {p : Fin (m+1) → FormalMultilinearSeries ℂ E ℂ}
    (h : ∀ i, HasFPowerSeriesAt (f i) (p i) 0) (c : Fin (m+1) → ℂ) {v : E}
    (hf : (∑ i, c i • f i) =ᶠ[radial v] 0) (n : ℕ) :
    ∑ i, c i * p i n (fun _ => v) = 0 := by
  have hs (s : Finset (Fin (m+1))) :
      HasFPowerSeriesAt (∑ i ∈ s, c i • f i) (∑ i ∈ s, c i • p i) 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using (h 0).const_smul (c := (0 : ℂ))
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (h i).const_smul.add ih
  have he := radial_zero (hs _) hf n
  let ℓ : FormalMultilinearSeries ℂ E ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun q => q n (fun _ => v), map_add' := by intros; rfl,
      map_smul' := by intros; rfl }
  change ℓ _ = 0 at he
  simp at he
  exact he

variable (ev : (d → ℂ) → A →ₐ[ℂ] ℂ) (y : (d → ℂ) → ι → ℂ)

def eval (g : ι → A) (z : E) (i : ι) : ℂ := ev z (g i)

private theorem lift_poly (x : d → A)
    (hx : ∀ᶠ z in 𝓝 (0 : E), ∀ i, ev z (x i) = z i)
    {n} (p : E [×n]→L[ℂ] ℂ) :
    ∃ a : A, ∀ᶠ z in 𝓝 (0 : E), ev z a = p (fun _ => z) := by
  classical
  let b := Pi.basisFun ℂ d
  refine ⟨∑ r : Fin n → d, (∏ i, x (r i)) * algebraMap ℂ A (p (fun i => b (r i))), ?_⟩
  filter_upwards [hx] with z hz
  have h := p.map_sum (fun _ i => z i • b i)
  have e : ∑ i, z i • b i = z := by simpa [b] using b.sum_repr z
  rw [e] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [p.map_smul_univ (fun i => z (r i)) (fun i => b (r i))]
  simp [map_prod, hz]

private def success {m} (g : Fin m → ι → A) : Set E :=
  {v | ∃ c : Fin m → ℂ, Works y (radial v) (eval ev (∑ r, c r • g r))}

private theorem worksMeagre
    (he : ∀ a, AnalyticAt ℂ (fun z => ev z a) 0)
    (hy : ∀ i, AnalyticAt ℂ (fun z => y z i) 0)
    (x : d → A) (hx : ∀ᶠ z in 𝓝 (0 : E), ∀ i, ev z (x i) = z i)
    (bad : ∀ g : ι → A, ¬Works y (𝓝 0) (eval ev g))
    {m} (g : Fin m → ι → A) :
    IsMeagre (success ev y g) := by
  induction m with
  | zero =>
    apply IsMeagre.mono _ IsMeagre.empty
    rintro v ⟨c, h⟩
    obtain ⟨z, hz⟩ := h.2.exists
    exact (hz (by ext i; simp [eval])).elim
  | succ m ih =>
    by_cases h : ∀ᶠ z in 𝓝 0, Collinear (y z) (eval ev (g 0) z)
    · -- First generator already collinear, hence zero and unnecessary.
      have hg : ∀ᶠ z in 𝓝 0, eval ev (g 0) z = 0 := by
        by_contra hh
        exact bad _ ⟨h, not_eventually.mp hh⟩
      apply IsMeagre.mono _ (ih (fun r => g r.succ))
      rintro v ⟨c, hc⟩
      refine ⟨fun r => c r.succ, hc.transfer ?_⟩
      filter_upwards [hg.filter_mono (radial_le v)] with z hz
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul, Fin.sum_univ_succ (n := m)]
      funext i
      have : ev z (g 0 i) = 0 := congrFun hz i
      simp [eval, this]
    -- Pick a violated relation.
    simp only [Collinear, eventually_all, not_forall] at h
    obtain ⟨i, j, h⟩ := h
    let f (r : Fin (m+1)) (z : E) :=
      y z i * ev z (g r j) - y z j * ev z (g r i)
    have h0 : ¬ f 0 =ᶠ[𝓝 0] 0 := fun he => h (he.mono fun _ hz => sub_eq_zero.mp hz)
    have ha (r) : AnalyticAt ℂ (f r) 0 :=
      ((hy i).mul (he _)).sub ((hy j).mul (he _))
    choose p hp using ha
    obtain ⟨n, w, hw⟩ := has_degree (hp 0) h0
    -- Lift the Taylor polynomials of this degree.
    choose a hla using fun r => lift_poly ev x hx (p r n)
    -- Eliminate.
    let G (r : Fin (m+1)) := a 0 • g r - a r • g 0
    apply IsMeagre.mono _ ((meagre_poly _ hw).union (ih fun r => G r.succ))
    rintro v ⟨c, hc⟩
    by_cases hv : p 0 n (fun _ => v) = 0
    · exact Or.inl hv
    right
    refine ⟨fun r => c r.succ, hc.transfer ?_⟩
    have hf : (∑ r, c r • f r) =ᶠ[radial v] 0 := by
      filter_upwards [hc.1] with z hz
      rw [Pi.zero_apply, ← sub_eq_zero.mpr (hz i j)]
      simp only [eval, f, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have hs := radial_sum hp c hf n
    have hG :
        ∑ r : Fin m, c r.succ • G r.succ =
          a 0 • (∑ r, c r • g r) - (∑ r, c r • a r) • g 0 := by
      calc
        _ = ∑ r, c r • G r := by rw [Fin.sum_univ_succ]; simp [G]
        _ = _ := by
          rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [show G r = _ - _ from rfl, smul_sub, smul_comm (c r) (a 0), smul_assoc]
    have hsupp : ∀ᶠ z in radial v, ∃ t : ℂ, t ≠ 0 ∧ z = t • v :=
      eventually_map.mpr ((eventually_mem_nhdsWithin).mono fun t ht => ⟨t, ht, rfl⟩)
    filter_upwards [(eventually_all.mpr hla).filter_mono (radial_le v), hsupp] with z hz ht
    obtain ⟨t, ht, he⟩ := ht
    have hz' (r) : ev z (a r) = p r n (fun _ => v) * t ^ n := by
      rw [hz, he, (p r n).map_smul_univ (fun _ => t) (fun _ => v)]
      simp [mul_comm]
    have heval : ev z (∑ r, c r • a r) = 0 := by
      simp only [map_sum, map_smul, hz', smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, hs,
        zero_mul]
    refine ⟨ev z (a 0), by rw [hz']; exact mul_ne_zero hv (pow_ne_zero _ ht), ?_⟩
    rw [hG]
    funext k
    simp only [eval, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_sub, map_mul, heval,
      zero_mul, sub_zero]

theorem repr {α M : Type} [AddCommMonoid M] [Module ℂ M] (u : α → M)
    {x : M} (hx : x ∈ Submodule.span ℂ (Set.range u)) :
    ∃ (n : ℕ) (w : Fin n → α) (c : Fin n → ℂ), x = ∑ i, c i • u (w i) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  let w := c.support.equivFin.symm
  refine ⟨_, fun i => w i, fun i => c (w i), ?_⟩
  rw [w.sum_comp (fun i => c i • u i)]
  exact (Finset.sum_attach ..).symm

/-- Line test. -/
theorem works_of_radial
    (he : ∀ a, AnalyticAt ℂ (fun z => ev z a) 0)
    (hy : ∀ i, AnalyticAt ℂ (fun z => y z i) 0)
    (x : d → A) (hx : ∀ᶠ z in 𝓝 (0 : E), ∀ i, ev z (x i) = z i)
    {α : Type} [Countable α] (u : α → ι → A)
    (span : ∀ g, g ∈ Submodule.span ℂ (Set.range u))
    (test : ∀ v : E, ∃ g : ι → A, Works y (radial v) (eval ev g)) :
    ∃ g : ι → A, Works y (𝓝 0) (eval ev g) := by
  by_contra! bad
  have h : IsMeagre (⋃ (n) (w : Fin n → α), success ev y (u ∘ w)) :=
    isMeagre_iUnion fun n => isMeagre_iUnion fun _ => worksMeagre ev y he hy x hx bad _
  apply not_isMeagre_of_isOpen (isOpen_univ (X := E)) Set.univ_nonempty
  refine h.mono fun v _ => ?_
  obtain ⟨g, hg⟩ := test v
  obtain ⟨n, w, c, rfl⟩ := repr _ (span g)
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨w, c, hg⟩⟩
