module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.ScaleBound
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.ScalarCosts


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

section scalar
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {ι : Type} [Fintype ι] {P : ι → Port S} {w : ℝ}

private theorem transfer (wheel : FluxLaws P) (c : ℝ) (d b : ι → ℝ) :
    ∑ i, d i * (influx P b i + c * b i) =
    ∑ i, b i * (influx P d i + c * d i) := by
  have key := wheel.reciprocity d b
  simp only [tsum_fintype] at key
  simp only [mul_add, Finset.sum_add_distrib, key]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem influx_shift_le (wheel : FluxLaws P) (hw : 0 < w)
    (hP : ∀ i, Width P i w) {b d : ι → ℝ} {N D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ i, 0 ≤ b i) (sum : (∑' i, b i) ≤ N)
    (hd : ∀ i, b i ≠ 0 → d i ≤ D)
    {v : S → ℝ} (hv : Filled P d v)
    (osc : ∀ i z, |d i - v ((P i).read w z)| ≤ D) :
    (∑ i, d i * (influx P b i + 2 * Real.pi / w * b i)) ≤
      N * (4 * Real.pi / w * D) := by
  have hc : 0 ≤ 4 * Real.pi / w * D := by positivity
  rw [transfer wheel]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sum hc)
  rw [tsum_fintype, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : b i = 0
  · rw [h, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hb i)
  have hu := (le_abs_self _).trans (wheel.bound hv (hP i) (osc i))
  refine (add_le_add hu (mul_le_mul_of_nonneg_left (hd i h)
    (show 0 ≤ 2 * Real.pi / w by positivity))).trans ?_
  exact le_of_eq (by ring)

end scalar

section
universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
variable {ι : Type} [Finite ι] {P : ι → Port S} {Q : ι → Port T} {w : ℝ}
variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
variable {a : X} {x : ι → X}

/-- Reciprocity estimate. The nonnegative barrier data `b` should have
bounded sum, be supported near a seam (where data are close to `a`),
and control discrepancies on rims via its scalar filling `r`. -/
theorem reciprocity [Charge.{u}] [FluxComparison.{u}] [Fresh]
    (hp : Legal P) (hq : Legal Q) (hw : 0 < w)
    (hP : ∀ i, Width P i w) (hQ : ∀ i, Width Q i w)
    {N D C : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C)
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (sum : (∑' i, b i) ≤ N)
    {r v : S → ℝ}
    (hd : ∀ i, b i ≠ 0 → dist a (x i) ≤ D)
    (hv : Filled P (fun i => dist a (x i)) v)
    (osc : ∀ i z, |dist a (x i) - v ((P i).read w z)| ≤ D)
    (hr : Filled P b r)
    (barrier : ∀ t : ℝ, t ∈ Set.Ico 0 1 →
      ∀ (f : S → X) (g : T → X),
      Filled P (slide (fun _ => a) x t) f →
      Filled Q (slide (fun _ => a) x t) g →
      ∀ i z, dist (f ((P i).read w z)) (g ((Q i).read w z)) ≤ C * r ((P i).read w z)) :
    |fee P x - fee Q x| ≤ C * (N * (4 * Real.pi / w * D)) := by
  let := Fintype.ofFinite ι
  have pp := Charge.for_fee hp X
  have pq := Charge.for_fee hq X
  rw [← sub_zero (fee P x), ← pp.const a, ← sub_zero (fee Q x), ← pq.const a]
  apply pp.compare hq
  intro t ht
  obtain ⟨f, hf⟩ := (PureSpace.rates hp).solve (slide (fun _ => a) x t)
  obtain ⟨g, hg⟩ := (PureSpace.rates hq).solve (slide (fun _ => a) x t)
  refine ⟨f, g, hf, hg, ?_⟩
  have bound := influx_shift_le (Fresh.scalar hp) hw hP hD hb sum hd hv osc
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound hC)
    (sub_nonneg.mpr ht.2.le))
  rw [tsum_fintype, tsum_fintype, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine ((FluxComparison.rules hp X).squeeze hq hf hg hr rfl (hP i) (hQ i)
    (barrier t ht f g hf hg i) (x i)).trans ?_
  have eq : dist (slide (fun _ => a) x t i) (x i) = (1 - t) * dist a (x i) := by
    simp [slide, step, Set.projIcc_of_mem _ (Set.Ico_subset_Icc_self ht)]
  rw [eq]
  exact le_of_eq (by ring)

end

open MetricMesh

/-! ### Barrier principle off changed seams -/

section

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] {ι : Type}

structure Passage (U : Set S) (e : S → T) (P : ι → Port S) (Q : ι → Port T) : Prop where
  isOpen : IsOpen U
  hol : ∀ x ∈ U, HolAt e x
  ocean : MapsTo e (U ∩ ocean P) (ocean Q)
  disk (i) : MapsTo e (U ∩ (P i).disk) (Q i).disk

end

/-- Maximum principle on common region. -/
class Barrier.{u} : Prop where
  bound {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [CompactSpace T]
    {ι : Type} [Finite ι] {P : ι → Port S} {Q : ι → Port T}
    (hp : Legal P) (hq : Legal Q) (loaded : Loaded P)
    {U : Set S} {e : S → T} (pass : Passage U e P Q)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
    {a : ι → X} {f : S → X} {g : T → X}
    (hf : Filled P a f) (hg : Filled Q a g)
    {b : ι → ℝ} {r : S → ℝ} (hr : Filled P b r) (hb : ∀ i, 0 ≤ b i)
    (high : ∀ x, x ∉ U → 1/2 < r x)
    {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ x ∈ U, dist (f x) (g (e x)) ≤ E) :
    ∀ x ∈ U, dist (f x) (g (e x)) ≤ 2 * E * r x

/-! ### Tracking input and collars -/

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {ι : Type}

def Here.{u} (M : Mesh ι) (p : ι → ℂ → S) (r : ι → ℂ → ℂ)
    (P : ι → Port S) (D : ℝ) : Prop :=
  ∀ {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
    {f : ι → ℂ → X} {L : ℝ≥0}, FaceLip L f → M.Fits f →
    ∀ {u}, Filled P (fun i => f i (r i 0)) u →
    ∀ i z, z ∈ patch → dist (u (p i z)) (f i z) ≤ D * L

variable {w : ℝ} {r : ℂ → ℂ} {p : ℂ → S} {P : Port S}

theorem Sits.zero (h : Sits w r p P) : r 0 ∈ patch :=
  interior_subset (h.into (by rw [norm_zero]; positivity))

theorem Sits.rimPoint (h : Sits w r p P) {s : ℝ} (hs : s ≤ w) (z : Circle) :
    r (Real.exp s • (z:ℂ)) ∈ interior patch ∧
    P.read s z = p (r (Real.exp s • (z:ℂ))) := by
  have hx : ‖Real.exp s • (z:ℂ)‖ ≤ Real.exp w := by
    simpa using Real.exp_le_exp.mpr hs
  refine ⟨h.into hx, ?_⟩
  rw [← h.atPoint _ hx]
  simp [Port.read, Port.radius, Port.add, Real.exp_add, Complex.real_smul, mul_assoc]

end

class Tracking.{u} : Prop where
  bound : ∀ (n : ℕ) {K w ρ : ℝ}, 1 ≤ K → 0 < w → 0 < ρ →
    ∃ D > (0:ℝ), ∀ {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S}
      {r : ι → ℂ → ℂ} {P : ι → Port S},
      M.Realizes g p → M.Bounded n → Cloth.Bounded g K →
      (∀ i, Sits w (r i) (p i) (P i)) →
      (∀ i, RadiusCriterion ρ (r i)) →
      Here.{u} M p r P D

/-! ### Local comparison -/

section

variable {ι S T : Type}

structure Crossing (U : Set S) (e : S → T) (p : ι → ℂ → S) (q : ι → ℂ → T) : Prop where
  all (i) {z} : z ∈ interior patch → p i z ∈ U
  move (i) {z} : z ∈ patch → p i z ∈ U → e (p i z) = q i z

variable [TopologicalSpace S] [ChartedSpace ℂ S]

structure Rig (p : ι → ℂ → S) (w : ℝ) (r : ι → ℂ → ℂ) (P : ι → Port S) : Prop where
  cover (x) : ∃ i z, z ∈ patch ∧ p i z = x
  sits (i) : Sits w (r i) (p i) (P i)
  legal : Legal P
  width (i) : Width P i w
  loaded : Loaded P

end

universe u

section

variable {ι : Type} {M N : Mesh ι}
variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]
variable {p : ι → ℂ → S} {P : ι → Port S}
  {q : ι → ℂ → T} {Q : ι → Port T}
  {U : Set S} {e : S → T} {w : ℝ} {r : ι → ℂ → ℂ}

private theorem fitsPost {A B : Type*} {f : ι → ℂ → A}
    (hf : M.Fits f) (g : A → B) : M.Fits (fun i z => g (f i z)) :=
  fun _ h t ht => congrArg g (hf h t ht)

private theorem osc [PureSpace ℝ] [DiskSpace ℝ]
    (dia : ∀ z ∈ patch, ∀ z' ∈ patch, dist z z' ≤ 2)
    (hp : Rig p w r P)
    {D : ℝ} (here : Here.{0} M p r P D)
    {f : ι → ℂ → ℝ} {L : ℝ≥0} (lip : FaceLip L f) (fits : M.Fits f)
    {v : S → ℝ} (hv : Filled P (fun i => f i (r i 0)) v)
    (i : ι) (z : Circle) :
    |f i (r i 0) - v ((P i).read w z)| ≤ (2 + D) * L := by
  have hs := hp.sits i
  obtain ⟨hz, eq⟩ := hs.rimPoint le_rfl z
  have hz' := interior_subset hz
  rw [eq, ← Real.dist_eq, add_mul]
  apply dist_triangle _ (f i (r i (Real.exp w • (z:ℂ)))) _ |>.trans
  apply add_le_add
  · rw [mul_comm]
    exact ((lip i).dist_le_mul _ hs.zero _ hz').trans
      (mul_le_mul_of_nonneg_left (dia _ hs.zero _ hz') L.coe_nonneg)
  · rw [dist_comm]
    exact here lip fits hv i _ hz'

private theorem high [PureSpace ℝ] [DiskSpace ℝ]
    (hp : Rig p w r P)
    {D : ℝ} (here : Here.{0} M p r P D)
    {t : ι → ℂ → ℝ} {δ : ℝ≥0} (small : D * δ < 1/2)
    (lip : FaceLip δ t) (fits : M.Fits t)
    (high : ∀ i z, z ∈ patch → p i z ∉ U → 1 ≤ t i z)
    {v : S → ℝ} (hv : Filled P (fun i => t i (r i 0)) v) :
    ∀ x, x ∉ U → 1/2 < v x := by
  intro x hx
  obtain ⟨i, z, hz, rfl⟩ := hp.cover x
  have h := here lip fits hv i z hz
  rw [Real.dist_eq, abs_le] at h
  linarith only [small, high i z hz hx, h.1]

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
  {L : ℝ≥0} {f : ι → ℂ → X} {a : X}

private theorem discrepancy
    (hp : Rig p w r P) (cross : Crossing U e p q)
    {D : ℝ} (here : Here.{u} M p r P D) (there : Here.{u} N q r Q D)
    (lip : FaceLip L f) (hf : M.Fits f) (gf : N.Fits f)
    {t : ℝ} {u : S → X} {v : T → X}
    (hu : Filled P (slide (fun _ => a) (fun i => f i (r i 0)) t) u)
    (hv : Filled Q (slide (fun _ => a) (fun i => f i (r i 0)) t) v) :
    ∀ x ∈ U, dist (u x) (v (e x)) ≤ 2 * (D * L) := by
  let go (b) := chord a b (step t)
  have lip' : FaceLip L (fun i z => go (f i z)) := by
    intro i
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz z' hz'
    exact (dist_chord_tip ..).trans
      ((mul_le_of_le_one_left dist_nonneg (step t).property.2).trans
        ((lip i).dist_le_mul _ hz _ hz'))
  intro x hx
  obtain ⟨i, z, hz, rfl⟩ := hp.cover x
  rw [cross.move i hz hx, two_mul]
  exact (dist_triangle_right ..).trans
    (add_le_add (here lip' (fitsPost hf go) hu i z hz)
      (there lip' (fitsPost gf go) hv i z hz))

variable [Fresh] [FluxComparison.{u}] [Charge.{u}] [Barrier.{u}] [DiskSpace ℝ]
  [IsSurface S] [CompactSpace S] [IsSurface T] [CompactSpace T] [Finite ι]

/-- Estimate provided overlap, tracking and a tent function `σ`. -/
theorem core_estimate
    (dia : ∀ z ∈ patch, ∀ z' ∈ patch, dist z z' ≤ 2)
    (hw : 0 < w) (hp : Rig p w r P) (hq : Rig q w r Q)
    (pass : Passage U e P Q) (cross : Crossing U e p q)
    (lip : FaceLip L f) (hf : M.Fits f) (gf : N.Fits f)
    {D B : ℝ} (hD : 0 < D) (hB : 0 < B)
    (here : Here.{u} M p r P D) (there : Here.{u} N q r Q D)
    (scalar : Here.{0} M p r P B)
    {δ : ℝ≥0} (small : B * δ < 1/2)
    {A k : ℝ} (hk : 0 < k)
    {σ : ι → ℂ → ℝ} (fits : M.Fits σ) (slow : FaceLip δ σ)
    (hi : ∀ i z, z ∈ patch → p i z ∉ U → 1 ≤ σ i z)
    (nn : ∀ i, 0 ≤ σ i (r i 0))
    (sum : (∑' i, σ i (r i 0)) ≤ A)
    (near : ∀ i, σ i (r i 0) ≠ 0 → dist a (f i (r i 0)) ≤ k * L) :
    |fee P (fun i => f i (r i 0)) - fee Q (fun i => f i (r i 0))| ≤
      (4 * D * (A * (4 * Real.pi / w * (2 + B + k)))) * (L:ℝ)^2 := by
  have := Fresh.pure
  have hL : 0 ≤ (L:ℝ) := L.coe_nonneg
  let d := fun i z => dist a (f i z)
  have dLip : FaceLip L d := by
    intro i
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    rw [show d i x = dist (f i x) a from dist_comm .., show d i y = dist (f i y) a from dist_comm ..]
    exact (abs_dist_sub_le _ _ a).trans ((lip i).dist_le_mul _ hx _ hy)
  have dFits := fitsPost hf (dist a)
  have rates := PureSpace.rates (X := ℝ) hp.legal
  obtain ⟨v, hv⟩ := rates.solve (fun i => d i (r i 0))
  obtain ⟨R, hR⟩ := rates.solve (fun i => σ i (r i 0))
  have highR := high hp scalar small slow fits hi hR
  have nonneg : 0 ≤ 2 * (D * L) := by positivity
  apply le_trans (reciprocity (a := a) hp.legal hq.legal hw hp.width hq.width
    (show 0 ≤ (2 + B + k) * L by positivity)
    (show 0 ≤ 2 * (2 * (D * L)) by positivity)
    nn sum _ hv _ hR _)
  · exact le_of_eq (by ring)
  · exact fun i h => (near i h).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hL)
  · exact fun i z => (osc dia hp scalar dLip dFits hv i z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk.le) hL)
  · intro t _ u₁ u₂ h₁ h₂ i z
    have H := discrepancy hp cross here there lip hf gf h₁ h₂
    obtain ⟨hz, e₁⟩ := (hp.sits i).rimPoint le_rfl z
    obtain ⟨_, e₂⟩ := (hq.sits i).rimPoint le_rfl z
    have mem := cross.all i hz
    rw [e₁, e₂, ← cross.move i (interior_subset hz) mem]
    exact Barrier.bound hp.legal hq.legal hp.loaded pass h₁ h₂ hR nn highR nonneg H _ mem

end

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
