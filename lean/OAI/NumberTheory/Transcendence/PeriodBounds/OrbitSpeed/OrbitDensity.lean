module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitGerm
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitDisplacement

/-!
# Reading the density on matrix orbits

Dial calculus and C.27 in GL coordinates.
Velocity and density furnished by `Wheel.Reads`; density even if the field
is given by orbit elements only on the open set.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec

namespace Dial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Dial E)

/-- Polarization. -/
def joint (x y : E × E) : ℝ :=
  (D.p x.1 y.1 + D.p x.2 y.2 + D.b x.1 y.2 + D.b y.1 x.2) / 2

lemma joint_self (x : E × E) : D.joint x x = D.bill x.1 x.2 := by
  unfold joint bill; ring

lemma bill_nonneg (x y) : 0 ≤ D.bill x y := D.positive x y

lemma bill_scale (s : ℝ) (x y) : D.bill (s • x) (s • y) = s ^ 2 * D.bill x y := by
  simp [bill]
  ring

-- Use the inner product Core's triangle lemma explicitly,
-- *not* introducing an instance for this inner product or norm.
private abbrev form : PreInnerProductSpace.Core ℝ (E × E) where
  inner := D.joint
  conj_inner_symm x y := by
    simp only [joint]
    rw [D.symm y.1, D.symm y.2]
    simp
    ring
  re_inner_nonneg x := by rw [joint_self]; exact D.positive ..
  add_left := by intros; simp [joint]; ring
  smul_left := by intros; simp [joint]; ring

lemma triangle (x y z w : E) :
    √(D.bill (x + z) (y + w)) ≤ √(D.bill x y) + √(D.bill z w) := by
  have := @SeminormedSpace.Core.norm_triangle _ _ _ _ (_) _
    (InnerProductSpace.Core.toSeminormedSpaceCore D.form) (x,y) (z,w)
  change √(D.joint _ _) ≤ √(D.joint _ _) + √(D.joint _ _) at this
  rwa [joint_self, joint_self, joint_self] at this

lemma bill_neg (x y : E) : D.bill (-x) (-y) = D.bill x y := by simp [bill]

lemma bill_diff_eq {x y z w : E} (h : D.bill (x - z) (y - w) = 0) :
    D.bill x y = D.bill z w := by
  have f {x y z w : E} (h : D.bill (x - z) (y - w) = 0) : D.bill x y ≤ D.bill z w := by
    apply (Real.sqrt_le_sqrt_iff (D.bill_nonneg ..)).mp
    simpa [h] using D.triangle (x-z) (y-w) z w
  exact le_antisymm (f h) (f (by rwa [← D.bill_neg, neg_sub, neg_sub]))

lemma bill_le (x y : E) : D.bill x y ≤ D.p x x + D.p y y := by
  have := D.positive x (-y)
  simp at this
  unfold bill
  linarith

lemma bill_congr {x y z w : E}
    (hx : D.p (x - z) (x - z) = 0)
    (hy : D.p (y - w) (y - w) = 0) :
    D.bill x y = D.bill z w :=
  D.bill_diff_eq (le_antisymm ((D.bill_le ..).trans (by rw [hx, hy]; simp))
    (D.bill_nonneg ..))

end Dial

open Filter MeasureTheory SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology NNReal Matrix.Norms.Frobenius
open NormedSpace
universe v

lemma exp_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : Matrix ι ι ℂ} (hv : star v = -v) (s : ℝ) :
    star (exp (s • v)) * exp (s • v) = 1 :=
  (exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.mem_iff.mpr (by rw [star_smul, hv]; simp))).1

variable {X : Type v} [MetricSpace X]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "F" => Matrix ι ι ℂ

/-- The action and a Lipschitz orbit. -/
structure Play (B : Form X) (R : F → X → X) (x : X) : Prop where
  iso : ∀ g, g.det ≠ 0 → Isometry (R g) ∧ B.MapsTo B (R g)
  one : ∀ y, R 1 y = y
  mul : ∀ g h, g.det ≠ 0 → h.det ≠ 0 → ∀ y, R (g * h) y = R g (R h y)
  lip : ∃ K, ∃ s ∈ 𝓝 1, LipschitzOnWith K (fun g => R g x) s

structure FormulaGL (B : Form X) (R : F → X → X) (x : X) (D : Dial F) : Prop
    extends Play B R x, Wheel.Reads B 1 (fun g => R g x) D

variable {B : Form X} {R : Matrix ι ι ℂ → X → X} {x : X} {D : Dial (Matrix ι ι ℂ)}

theorem Play.dial
    [CompleteSpace X] [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
    [Engine.{0,v}]
    (h : Play B R x) (hB : B.Valid) :
    ∃ D, FormulaGL B R x D := by
  let a : Wheel B 1 (fun g => R g x) := {
    lip := h.lip
    join := fun p => p.1 * p.2
    smooth := contDiffAt_fst.mul contDiffAt_snd
    unit := by simp
    move := R
    iso := (vet_thick vet_one).mono h.iso
    acts := by
      rw [nhds_prod_eq]
      filter_upwards [prod_mem_prod (vet_thick vet_one) (vet_thick vet_one)]
        with p hp using h.mul _ _ hp.1 hp.2 x
  }
  obtain ⟨D, hd⟩ := Engine.dial hB a
  exact ⟨D, h, hd⟩

lemma left_deriv {z : ℂ} {g : ℂ → F} (hg : ContDiffAt ℝ 1 g z) :
    HasStrictFDerivAt (fun w => (g z)⁻¹ * g w) (left g z) z :=
  (ContinuousLinearMap.mul ℝ F _).hasStrictFDerivAt.comp z
    (hg.hasStrictFDerivAt one_ne_zero)

namespace FormulaGL

/-- One can even specify orbit representatives just locally. -/
lemma local_density (h : FormulaGL B R x D) {s : Set ℂ} (hs : IsOpen s)
    (f : ℂ → X) (T : ℂ → ℂ →L[ℝ] F)
    (hf : ∀ z ∈ s, ∃ g : ℂ → F, ContDiffAt ℝ 1 g z ∧ (g z).det ≠ 0 ∧
      T z = left g z ∧ ∀ᶠ w in 𝓝 z, f w = R (g w) x) :
    LocallyLipschitzOn s f ∧ ∀ᵐ z ∂volume.restrict s, D.At B f z (T z) := by
  refine h.test hs _ _ fun z hz => ?_
  obtain ⟨g, hg, hd, ht, eq⟩ := hf z hz
  have hi : (g z)⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv,hd]
  rw [ht]
  exact ⟨_, _, (h.iso _ hi).1, (h.iso _ hi).2,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), left_deriv hg, by
      filter_upwards [eq, hg.continuousAt.eventually (vet_thick hd)]
        with w hw hgw
      rw [Function.comp_apply, hw, ← h.mul _ _ hi hgw]
      rfl⟩

lemma density (h : FormulaGL B R x D) {s : Set ℂ} (hs : IsOpen s)
    {g : ℂ → F} (hg : ContDiffOn ℝ 1 g s) (hd : ∀ z ∈ s, (g z).det ≠ 0)
    {f : ℂ → X} (eq : ∀ z ∈ s, f z = R (g z) x) :
    LocallyLipschitzOn s f ∧ ∀ᵐ z ∂volume.restrict s, D.At B f z (left g z) :=
  h.local_density hs f (left g) fun z hz =>
    ⟨g,hg.contDiffAt (hs.mem_nhds hz),hd z hz,rfl,(hs.eventually_mem hz).mono eq⟩

lemma velocity (h : FormulaGL B R x D)
    {g : ℝ → F} {v} (hg : HasDerivAt g v 0) (h0 : g 0 = 1) :
    Tendsto (fun t => dist (R (g t) x) x ^ 2 / t ^ 2) (𝓝[≠] 0) (𝓝 (D.p v v)) := by
  simpa only [h.one] using h.speed _ _ hg h0

lemma kernel (h : FormulaGL B R x D) {v : F}
    (hf : ∀ t : ℝ, R (exp (t • v)) x = x) : D.p v v = 0 :=
  tendsto_nhds_unique (h.velocity (MExp.deriv_zero ℝ v) (by simp)) (by simp [hf])

lemma kernel_skew (h : FormulaGL B R x D) (hf : ∀ g, star g * g = 1 → R g x = x)
    {v : F} (hv : star v = -v) : D.p v v = 0 :=
  h.kernel (fun t => hf _ (exp_unitary hv t))

theorem coincide (h : FormulaGL B R x D) (hfix : ∀ g, star g * g = 1 → R g x = x)
    {s : Set ℂ} (hs : IsOpen s)
    {g g' : ℂ → F}
    (hg : ContDiffOn ℝ 1 g s) (hd : ∀ z ∈ s, (g z).det ≠ 0)
    (hg' : ContDiffOn ℝ 1 g' s) (hd' : ∀ z ∈ s, (g' z).det ≠ 0)
    {f f' : ℂ → X} (eq : ∀ z ∈ s, f z = R (g z) x) (eq' : ∀ z ∈ s, f' z = R (g' z) x) :
    ∀ᵐ z ∂volume.restrict s,
      (∀ v, star (left g z v - left g' z v) = -(left g z v - left g' z v)) →
        B.cost f z = B.cost f' z := by
  filter_upwards [(h.density hs hg hd eq).2, (h.density hs hg' hd' eq').2]
    with z a b k
  rw [a.cost, b.cost]
  exact D.bill_congr (h.kernel_skew hfix (k _)) (h.kernel_skew hfix (k _))

end FormulaGL

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
