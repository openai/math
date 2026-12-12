module

public import OAI.NumberTheory.Transcendence.Exponential.Heights.Bound

/-! # The Tate trick

Analytic lemmas on exponentially rescaled limits with bounded
perturbations; application to canonical heights (`HeightSpec`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

namespace OAI.NumberTheory.Transcendence.Exponential.Heights

def scale (r : ℝ) (u : ℕ → ℝ) := limUnder atTop fun n => u n / r ^ n

variable {r c : ℝ} {u : ℕ → ℝ}

private lemma scale_step (hr : 1 < r) (h : ∀ n, |u (n+1) - r * u n| ≤ c) (n : ℕ) :
    dist (u n / r^n) (u (n+1) / r^(n+1)) ≤ c / r * r⁻¹ ^ n := by
  have : 0 < r := by linarith
  rw [dist_comm, Real.dist_eq, pow_succ,
    show u (n+1) / (r^n*r) - u n / r^n = (u (n+1)-r*u n) / (r^n*r) by field_simp,
    abs_div, abs_of_pos (show 0 < r^n*r by positivity), inv_pow]
  refine (div_le_div_of_nonneg_right (h n) (show 0 ≤ r^n*r by positivity)).trans_eq ?_
  ring

lemma tendsto_scale (hr : 1 < r) (h : ∀ n, |u (n+1) - r * u n| ≤ c) :
    Tendsto (fun n => u n / r^n) atTop (𝓝 (scale r u)) :=
  (cauchySeq_of_le_geometric _ _ (inv_lt_one_of_one_lt₀ hr) (scale_step hr h)).tendsto_limUnder

lemma bound_scale (hr : 1 < r) (h : ∀ n, |u (n+1) - r * u n| ≤ c) (n : ℕ) :
    |u n / r^n - scale r u| ≤ c / (r - 1) / r^n := by
  rw [← Real.dist_eq]
  refine (dist_le_of_le_geometric_of_tendsto _ _ (inv_lt_one_of_one_lt₀ hr)
    (scale_step hr h) (tendsto_scale hr h) n).trans_eq ?_
  have : 0 < r := by linarith
  rw [inv_pow]
  field_simp

lemma tendsto_perturb (hr : 1 < r) {a} {w : ℕ → ℝ} (h : Tendsto u atTop (𝓝 a))
    (b : ∀ n, |w n - u n| ≤ c / r^n) :
    Tendsto w atTop (𝓝 a) :=
  h.congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm,Real.dist_eq]; exact b n)
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr)))

lemma tendsto_scale_perturb (hr : 1 < r) {a} {w : ℕ → ℝ}
    (h : Tendsto (fun n => u n / r^n) atTop (𝓝 a))
    (b : ∀ n, |w n - u n| ≤ c) :
    Tendsto (fun n => w n / r^n) atTop (𝓝 a) := by
  refine tendsto_perturb (c := c) hr h (fun n => ?_)
  rw [← sub_div, abs_div, abs_of_pos (show 0 < r^n by positivity)]
  exact div_le_div_of_nonneg_right (b n) (by positivity)

/-! ## Almost additive functions -/

variable {G : Type*} [AddCommMonoid G]

def defect (f : G → ℝ) (x y : G) := f (x+y) - (f x + f y)
def NearAdd (f : G → ℝ) (c : ℝ) := ∀ x y, |defect f x y| ≤ c
def slope (f : G → ℝ) (x : G) := scale 2 (fun n => f ((2^n : ℕ) • x))

namespace NearAdd

variable {f : G → ℝ} (h : NearAdd f c)
include h

lemma step (x : G) (n : ℕ) :
    |f ((2^(n+1) : ℕ) • x) - 2 * f ((2^n : ℕ) • x)| ≤ c := by
  rw [pow_succ', mul_smul, two_smul, two_mul]
  exact h _ _

lemma tendsto (x : G) : Tendsto (fun n : ℕ => f ((2^n : ℕ) • x) / 2^n)
    atTop (𝓝 (slope f x)) :=
  tendsto_scale (by norm_num) (h.step x)

lemma bound (x : G) (n : ℕ) :
    |f ((2^n : ℕ) • x) / 2^n - slope f x| ≤ c / 2^n := by
  simpa [slope, show (2:ℝ)-1=1 by norm_num] using
    bound_scale (r := 2) (u := fun n => f ((2^n : ℕ) • x)) (by norm_num) (h.step x) n

lemma add (x y : G) : slope f (x+y) = slope f x + slope f y := by
  apply tendsto_nhds_unique (h.tendsto _)
  refine tendsto_scale_perturb (u := fun n => f ((2^n : ℕ) • x) + f ((2^n : ℕ) • y))
    (c := c) (by norm_num) ?_ (fun n => ?_)
  · simpa only [add_div] using (h.tendsto x).add (h.tendsto y)
  · rw [smul_add]
    exact h _ _

/-- The slope homomorphism. -/
def hom : G →+ ℝ := .mk' _ h.add

lemma slope_nsmul (x : G) (n : ℕ) :
    slope f (n • x) = n * slope f x := by
  change h.hom _ = _ * h.hom _
  rw [map_nsmul,nsmul_eq_mul]

lemma continuous [TopologicalSpace G] [ContinuousAdd G] (hf : Continuous f) :
    Continuous (slope f) := by
  have hu : TendstoUniformly (fun n : ℕ => fun x => f ((2^n : ℕ) • x) / 2^n)
      (slope f) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have := (tendsto_const_nhds (x := c)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    filter_upwards [this.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm,Real.dist_eq]
    exact (h.bound x n).trans_lt hn
  exact hu.continuous (Eventually.of_forall fun n => by fun_prop).frequently

lemma shift_difference (x : G) (i j : ℕ)
    (e : ∀ n : ℕ, defect f (i • x) (n • x) = defect f (j • x) (n • x)) :
    f (i • x) - f (j • x) = (i - (j : ℝ)) * slope f x := by
  have e' (m n : ℕ) :
      f ((m * i + n) • x) - f ((m * j + n) • x) =
        m * (f (i • x) - f (j • x)) := by
    induction m generalizing n with
    | zero => simp
    | succ m ih =>
      have a := e (m * i + n)
      rw [defect,defect,← add_smul, ← add_smul,
        show j + (m*i+n) = m*i + (j+n) by ac_rfl] at a
      rw [Nat.cast_succ,
        show m.succ*i+n = i+(m*i+n) by rw [Nat.succ_mul]; ac_rfl,
        show m.succ*j+n = m*j+(j+n) by rw [Nat.succ_mul]; ac_rfl]
      linarith [ih (j+n)]
  rw [sub_mul, ← h.slope_nsmul, ← h.slope_nsmul]
  exact tendsto_nhds_unique tendsto_const_nhds
    (((h.tendsto (i • x)).sub (h.tendsto (j • x))).congr
      (fun n => by
        have := e' (2^n) 0
        simp only [add_zero, Nat.cast_pow, Nat.cast_ofNat, mul_smul] at this
        rw [← sub_div,this,mul_div_cancel_left₀ _ (by positivity)]))

end NearAdd

/-! ## Canonical heights -/

namespace Canonical

variable {A B : AGp (Sp qbar)} (hA : A.AbVar) (hB : B.AbVar)

lemma height_pull (p : PrintPair B.alg.X) (f : A ⟶ B) (x : A.ratPt) :
    (p.pull f.alg.hom).height x.val = p.height (f.pt _ x).val := by
  rw [p.height_pull, AGp.alg_val]

include hA

lemma present (L : A.Line) : ∃ p : PrintPair A.alg.X, p.line = L := by
  have := hA.projective
  exact PrintPair.exists_presentation A.alg.π L

variable [Square] {L M : A.Line} {p : PrintPair A.alg.X}

lemma nsmul_estimate (h : A.IsEven L) (e : p.line.Isomorphic L) (n : ℕ) :
    ∃ C, ∀ x : A.ratPt, |p.height (n • x).val - (n:ℝ)^2 * p.height x.val| ≤ C := by
  have := hA.projective
  obtain ⟨q,hq,hq'⟩ := p.exists_pow (n^2)
  have he : (p.pull (n • 𝟙 A).alg.hom).line.Isomorphic q.line := by
    rw [PrintPair.line_pull,hq]
    exact (e.pull _).trans ((Square.nsmul hA h n).trans (e.symm.pow _))
  obtain ⟨C,hC⟩ := PrintPair.height_bound A.alg.π he
  refine ⟨C,fun x => ?_⟩
  have hx := hC x.val x.property
  rwa [height_pull p _ x, hq', Nat.cast_pow,
    show (n • 𝟙 A).pt _ x = n • x by simp] at hx

lemma step (h : A.IsEven L) (e : p.line.Isomorphic L) :
    ∃ C, ∀ (x : A.ratPt) (n : ℕ),
      |p.height ((2^(n+1) : ℕ) • x).val - 4 * p.height ((2^n : ℕ) • x).val| ≤ C := by
  obtain ⟨C,hC⟩ := nsmul_estimate hA h e 2
  refine ⟨C,fun x n => ?_⟩
  rw [pow_succ',mul_smul, show (4:ℝ) = ((2:ℕ):ℝ)^2 by norm_num]
  exact hC _

lemma convergence (h : A.IsEven L) (e : p.line.Isomorphic L) (x : A.ratPt) :
    Tendsto (fun n : ℕ => p.height ((2^n : ℕ) • x).val / 4^n) atTop (𝓝 (A.nt L x)) := by
  have := hA.projective
  obtain ⟨q,hq,hq'⟩ := PrintPair.exists_weil A.alg.π L
  have iq : q.line.Isomorphic L := by rw [hq]
  obtain ⟨C,hC⟩ := step hA h iq
  obtain ⟨D,hD⟩ := PrintPair.height_bound A.alg.π (e.trans iq.symm)
  rw [AGp.nt,← hq']
  exact tendsto_scale_perturb (by norm_num) (tendsto_scale (by norm_num) (hC x))
    (fun n => hD _ ((2^n : ℕ) • x).property)

lemma error (h : A.IsEven L) (e : p.line.Isomorphic L) :
    ∃ C, ∀ x : A.ratPt, |p.height x.val - A.nt L x| ≤ C := by
  obtain ⟨C,hC⟩ := step hA h e
  refine ⟨C / (4 - 1), fun x => ?_⟩
  rw [← (convergence hA h e x).limUnder_eq]
  simpa [scale] using bound_scale (r := 4) (u := fun n => p.height ((2^n : ℕ) • x).val)
    (by norm_num) (hC x) 0

omit [Square] in
lemma present_iso (L : A.Line) : ∃ p : PrintPair A.alg.X, p.line.Isomorphic L :=
  let ⟨p,e⟩ := present hA L
  ⟨p, by rw [e]⟩

lemma iso (h : A.IsEven L) (e : L.Isomorphic M) (x : A.ratPt) :
    A.nt L x = A.nt M x := by
  obtain ⟨p,hp⟩ := present_iso hA L
  exact tendsto_nhds_unique (convergence hA h hp x)
    (convergence hA (h.iso e) (hp.trans e) x)

lemma mul (h : A.IsEven L) (k : A.IsEven M) (x : A.ratPt) :
    A.nt (L * M) x = A.nt L x + A.nt M x := by
  obtain ⟨p,hp⟩ := present_iso hA L
  obtain ⟨q,hq⟩ := present_iso hA M
  have e : (p.tensor q).line.Isomorphic (L * M) := by
    rw [p.line_tensor]
    exact hp.mul hq
  apply tendsto_nhds_unique (convergence hA (h.mul k) e x)
  simp only [PrintPair.height_tensor,add_div]
  exact (convergence hA h hp x).add (convergence hA k hq x)

include hB in
lemma pull (f : A ⟶ B) {N : B.Line} (h : B.IsEven N) (x : A.ratPt) :
    A.nt (f.alg.hom.lineMap N) x = B.nt N (f.pt _ x) := by
  obtain ⟨p,hp⟩ := present_iso hB N
  have e : (p.pull f.alg.hom).line.Isomorphic (f.alg.hom.lineMap N) := by
    rw [p.line_pull]
    exact hp.pull _
  apply tendsto_nhds_unique (convergence hA (h.pull f) e x)
  simp only [height_pull,map_nsmul]
  exact convergence hB h hp _

lemma nsmul (h : A.IsEven L) (n : ℕ) (x : A.ratPt) :
    A.nt L (n • x) = (n:ℝ)^2 * A.nt L x := by
  obtain ⟨p,hp⟩ := present_iso hA L
  obtain ⟨C,hC⟩ := nsmul_estimate hA h hp n
  apply tendsto_nhds_unique (convergence hA h hp (n • x))
  refine tendsto_scale_perturb (u := fun j => (n:ℝ)^2 * p.height ((2^j : ℕ) • x).val)
    (c := C) (by norm_num) ?_ (fun j => ?_)
  · simpa only [mul_div_assoc] using (convergence hA h hp x).const_mul ((n:ℝ)^2)
  · rw [smul_comm _ n]
    exact hC _

end Canonical

theorem HeightSpec.assemblyStep [Square] : HeightSpec where
  exists_presentation := Canonical.present
  convergence hA _ h _ e := Canonical.convergence hA h e
  nt_iso hA := Canonical.iso hA
  nt_mul hA := Canonical.mul hA
  nt_pull hA hB f := Canonical.pull hA hB f
  nt_nsmul hA := Canonical.nsmul hA

end OAI.NumberTheory.Transcendence.Exponential.Heights
