module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectGate
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect

open Real Filter Topology
open scoped NNReal
open OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- Three conditions on a vertex approaching a square.

`v` is the length against the baseline `b`.
`w` is the length against `P`.
`s` is the diagonal length against `E`.
`a` is the length `bE`.

The configurations of interest have a product form for `b`, `E`,
`P`. In particular the angle at `E` is right (i.e., a Pythagorean
identity). -/
structure Near (a v w s ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  base : v ≤ a + 2 * ε
  via : w ≤ a + 2 * ε
  diagonal : √2 * a ≤ s + ε

/-- A tolerance for `Near`. -/
def tolerance (a v w s : ℝ) : ℝ :=
  max (max 0 (√2 * a - s)) (max (v - a) (w - a))

namespace Near
variable {a v w s ε : ℝ}

lemma mono (h : Near a v w s ε) {ε' : ℝ} (he : ε ≤ ε') :
    Near a v w s ε' :=
  ⟨h.nonneg.trans he, h.base.trans (by gcongr), h.via.trans (by gcongr),
    h.diagonal.trans (by gcongr)⟩

lemma mul (h : Near a v w s ε) {r : ℝ} (hr : 0 ≤ r) :
    Near (r * a) (r * v) (r * w) (r * s) (r * ε) := by
  refine ⟨mul_nonneg hr h.nonneg, ?_, ?_, ?_⟩
  · rw [mul_left_comm, ← mul_add]
    gcongr
    exact h.base
  · rw [mul_left_comm, ← mul_add]
    gcongr
    exact h.via
  · rw [mul_left_comm, ← mul_add]
    gcongr
    exact h.diagonal

lemma of_tolerance (a v w s : ℝ) : Near a v w s (tolerance a v w s) := by
  have h : max 0 (√2 * a - s) ≤ tolerance a v w s := le_max_left _ _
  have g : max (v - a) (w - a) ≤ tolerance a v w s := le_max_right _ _
  rw [max_le_iff] at h g
  constructor <;> linarith [h.1, h.2, g.1, g.2]

end Near

variable {M X : Type*} [MetricSpace M] [MetricSpace X]

/-- A copy of main space × external reading ray (height is
nonnegative time). -/
structure Screen (M X : Type*) [MetricSpace M] [MetricSpace X] where
  pt : M → ℝ≥0 → X
  speed : ℝ
  nonneg : 0 ≤ speed
  sq (z y : M) (t s : ℝ≥0) :
    dist (pt z t) (pt y s) ^ 2 =
    dist z y ^ 2 + ((t : ℝ) - s) ^ 2 * speed ^ 2

namespace Screen
variable (R : Screen M X)

def ray (z : M) : Ray X where
  path := R.pt z
  speed := R.speed
  dist_eq s t := by
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg R.nonneg)).mp
    rw [R.sq, dist_self, mul_pow, NNReal.dist_eq, sq_abs]
    ring

def near (z y : M) (u : X) (ε : ℝ) : Prop :=
  Near R.speed (dist (R.pt z 0) u) (dist (R.pt y 1) u)
    (dist (R.pt z 1) u) ε

end Screen

/-- One-copy estimate, possibly with error. -/
structure Single (H a D δ d : ℝ) : Prop where
  lower : √(H ^ 2 * a ^ 2 + D ^ 2) ≤ d + δ
  upper : d ≤ δ + √(H ^ 2 * a ^ 2 + H / (H - 1) * D ^ 2)

/-- Certificate for the geometric comparison including the ray flow. -/
structure View [Space X] [CompleteSpace X] (R : Screen M X)
    (z y : M) (u : X) (δ : ℝ) : Prop where
  bus (Z : M) (t : ℝ≥0) :
    (R.ray z).bus (R.pt Z t) = -(t : ℝ) * R.speed ^ 2
  advance (Z : M) (t : ℝ≥0) : (R.ray z).flow 1 (R.pt Z t) = R.pt Z (t + 1)
  halfway : (R.ray z).bus (chord (R.pt z 0) (R.pt y 1) halfTime) =
    -(R.speed ^ 2) / 2
  meeting : dist (chord (R.pt z 0) (R.pt y 1) halfTime)
    (chord (R.pt z 1) u halfTime) ≤ δ
  error : |(R.ray z).bus u| ≤ R.speed * δ
  flows : dist ((R.ray z).flow 1 u) (R.pt y 1) ≤ δ
  domination (Z : M) (t : ℝ≥0) :
    dist (R.pt y 1) (R.pt Z (t + 1)) ≤ dist u (R.pt Z t) + δ
  single (Z : M) (H : ℝ≥0) (h : 2 ≤ (H : ℝ)) :
    Single H R.speed (dist y Z) δ (dist u (R.pt Z H))

/-! ## Estimate forms in the limit -/

def gain (H a D d : ℝ) : Prop :=
  0 ≤ d ^ 2 - H ^ 2 * a ^ 2 - D ^ 2 ∧ d ^ 2 - H ^ 2 * a ^ 2 - D ^ 2 ≤ D ^ 2 / (H-1)

/-- Corrected squared distance. -/
def corrected (H J a d : ℝ) : ℝ :=
  d ^ 2 - (H ^ 2 + J ^ 2) * a ^ 2

/-- Recovery of squared distance `D^2` at two amplitudes.
`c` is the corrected measurement. -/
def recovery (H J a D c : ℝ) : Prop :=
  0 ≤ c - D ^ 2 ∧
  c - D ^ 2 ≤ D ^ 2 / (J-1) + (J ^ 2 * a ^ 2 + J * D ^ 2 / (J-1)) / (H-1)

/-- Conventions for taking a macroscopic limit. Multiply by `factor`
(each unit-distance has this length in the new units). -/
structure Zoom (ι : Type*) where
  l : Filter ι
  ne : l.NeBot
  factor : ι → ℝ
  pos : ∀ i, 0 < factor i

attribute [instance] Zoom.ne

namespace Zoom

variable {ι : Type*} (Z : Zoom ι)

def sees (f : ι → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i => Z.factor i * f i) Z.l (𝓝 a)

def seesSq (f : ι → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun i => Z.factor i ^ 2 * f i) Z.l (𝓝 a)

variable {Z} {f g : ι → ℝ} {a b : ℝ}

lemma sees.max (hf : Z.sees f a) (hg : Z.sees g b) :
    Z.sees (fun i => max (f i) (g i)) (max a b) := by
  unfold sees at *
  simpa only [mul_max_of_nonneg _ _ (Z.pos _).le] using hf.max hg

lemma sees.max_zero (hf : Z.sees f 0) (hg : Z.sees g 0) :
    Z.sees (fun i => Max.max (f i) (g i)) 0 := by
  simpa using hf.max hg

lemma sees.div_const (hf : Z.sees f a) (r : ℝ) :
    Z.sees (fun i => f i / r) (a / r) := by
  unfold sees at *
  simpa only [← mul_div_assoc] using hf.div_const r

lemma sees.add (hf : Z.sees f a) (hg : Z.sees g b) :
    Z.sees (fun i => f i + g i) (a + b) := by
  unfold sees at *
  simpa only [mul_add] using hf.add hg

lemma sees.le (hf : Z.sees f a) (hg : Z.sees g b) (le : ∀ᶠ i in Z.l, f i ≤ g i) : a ≤ b :=
  le_of_tendsto_of_tendsto hf hg
    (le.mono fun i h => mul_le_mul_of_nonneg_left h (Z.pos i).le)

lemma sees.slack {d : ι → ℝ} (hf : Z.sees f a) (hg : Z.sees g b) (hd : Z.sees d 0)
    (h : ∀ᶠ i in Z.l, f i ≤ g i + d i) : a ≤ b :=
  (add_zero b) ▸ hf.le (hg.add hd) h

lemma sees.mul (hf : Z.sees f a) (hg : Z.sees g b) :
    Z.seesSq (fun i => f i * g i) (a * b) := by
  unfold sees at *
  exact (hf.mul hg).congr' (.of_forall fun _ => by ring)

lemma sees.squeeze {d : ι → ℝ} (hf : Z.sees f a) (hg : Z.sees g a)
    (h : ∀ᶠ i in Z.l, f i ≤ d i ∧ d i ≤ g i) : Z.sees d a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hg
    (h.mono fun i hi => mul_le_mul_of_nonneg_left hi.1 (Z.pos i).le)
    (h.mono fun i hi => mul_le_mul_of_nonneg_left hi.2 (Z.pos i).le)

end Zoom

/-- Limit passage kit for `Near`, `View`, `Single`, `Focus`. -/
structure Zoom.Pass {ι : Type*} (Z : Zoom ι) : Prop where
  tolerance_zero {a v w s : ι → ℝ} {L : ℝ}
    (ha : Z.sees a L) (hv : Z.sees v L) (hw : Z.sees w L) (hs : Z.sees s (√2 * L)) :
    Z.sees (fun i => tolerance (a i) (v i) (w i) (s i)) 0
  vanishes {a ε : ι → ℝ} {L : ℝ} (ha : Z.sees a L) (he : Z.sees ε 0) :
    Z.sees (fun i => blur (a i) (ε i)) 0
  third {δ : ι → ℝ} (hδ : Z.sees δ 0) : Z.sees (fun i => δ i / 3) 0
  residual {δ d : ι → ℝ} (hδ : Z.sees δ 0)
    (hd : ∀ᶠ i in Z.l, 0 ≤ d i ∧ d i ≤ δ i) : Z.sees d 0
  residualSq {a δ b : ι → ℝ} {L : ℝ} (ha : Z.sees a L) (hδ : Z.sees δ 0)
    (hb : ∀ᶠ i in Z.l, |b i| ≤ a i * δ i) : Z.seesSq b 0
  gain {a D δ d : ι → ℝ} {H a₀ D₀ d₀ : ℝ}
    (hH : 2 ≤ H) (ha : Z.sees a a₀) (hD : Z.sees D D₀)
    (hδ : Z.sees δ 0) (hd : Z.sees d d₀)
    (h : ∀ᶠ i in Z.l, Single H (a i) (D i) (δ i) (d i)) : gain H a₀ D₀ d₀
  recovery {a D δ d : ι → ℝ} {H J a₀ D₀ d₀ : ℝ}
    (hH : 2 ≤ H) (hJ : 2 ≤ J) (ha : Z.sees a a₀) (hD : Z.sees D D₀)
    (hδ : Z.sees δ 0) (hd : Z.sees d d₀)
    (h : ∀ᶠ i in Z.l, Focus H J (a i) (D i) (δ i) (d i)) :
    recovery H J a₀ D₀ (corrected H J a₀ d₀)

universe u

structure Extraction : Prop where
  pass {ι : Type u} (Z : Zoom ι) : Z.Pass
  recover {H J a D d : ℝ} (hH : 2 ≤ H) (hJ : 2 ≤ J) (h : Focus H J a D 0 d) :
    recovery H J a D (corrected H J a d)
  cube {a D : ℝ} {c : ℝ → ℝ}
    (h : ∀ᶠ J in atTop, recovery (J^3) J a D (c J)) :
    Tendsto c atTop (𝓝 (D ^ 2))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Rect
