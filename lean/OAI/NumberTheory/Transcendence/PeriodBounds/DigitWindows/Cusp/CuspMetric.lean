module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.LimitFiltration
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.FlagLimits
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskGaugeLimits


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Filter Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
open NormedSpace (exp)
open scoped Matrix.Norms.Frobenius Topology Asymptotics

namespace Foam

variable {n : Type} [DecidableEq n] [Fintype n]

/-- d = D⁻¹. -/
def brine (m : n → ℤ) (t : ℝ) : Mat n :=
  diagonal fun i => ((t ^ ((1/2 : ℝ) * m i) : ℝ) : ℂ)

def rim (m : n → ℤ) (N : Mat n) : Mat n :=
  Matrix.of fun i j => if m i - m j = -2 then N i j else 0

def salinity (m : n → ℤ) (Q : Mat n) : Mat n :=
  Matrix.of fun i j => if m i + m j = 0 then Q i j else 0

/-- Flag on weight grades, in the same coordinates.
Compare `OAI.NumberTheory.Transcendence.IteratedPeriods.Reach.Snowfield`, Crest. -/
def sand (m : n → ℤ) (M : Groups.MHS n) : Filtration n :=
  fun p => ⨅ a : ℤ, Submodule.comap
    (diagonal (fun i => if m i = a then (1 : ℂ) else 0)).mulVecLin
    (M.W (a - 1) ⊔ (M.W a ⊓ M.F p))

lemma mem_sand (m : n → ℤ) (M : Groups.MHS n) (p : ℤ) (v : n → ℂ) :
    v ∈ sand m M p ↔ ∀ a : ℤ,
      diagonal (fun i => if m i = a then (1 : ℂ) else 0) *ᵥ v ∈
        (M.W (a - 1) ⊔ (M.W a ⊓ M.F p) : Submodule ℂ (n → ℂ)) :=
  Submodule.mem_iInf _

def pearl (m : n → ℤ) (N : Mat n) (M : Groups.MHS n) : Filtration n :=
  push (exp (Complex.I • rim m N)) (sand m M)

open scoped ComplexOrder in
/-- A matrix is moving from limit coordinates back to a model with
the original fixed pairing. -/
structure Swell (m : n → ℤ) (B : Pairing n) (G : Filtration n) (R : Mat n) :
    Prop where
  unit : IsUnit R
  real (i j) : star (R i j) = R i j
  q : Rᴴ * B.Q * R = salinity m B.Q
  flag : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal B 0 (push R G)
  weil : IsUnit (R⁻¹ * B.C (push R G) * R)
  metric : (Rᴴ * B.H (push R G) * R).PosDef
  opposed (p) : IsCompl (G p) (Groups.conjSub (G (1-p)))

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The extending gauge varies Lipschitzly in w uniformly near
the center. Here g is specified from the center; express also the
extension relative to the *current* limiting flag. -/
def Spray (N : Mat n) (f : X → ℂ → Filtration n) (x : X)
    (M : X → Groups.MHS n) : Prop :=
  ∃ g : X × ℂ → Mat n,
    AnalyticAt ℂ g (x, 0) ∧ g (x, 0) = 1 ∧
    (∀ᶠ y in 𝓝 x, (M y).F = push (g (y, 0)) (M x).F) ∧
    (∀ᶠ a in 𝓝 x ×ˢ comap Complex.im atTop,
      f a.1 a.2 = push (exp (a.2 • N))
        (push (g (a.1, qCover 1 a.2) * (g (a.1, 0))⁻¹) (M a.1).F)) ∧
    (fun t => g t * (g (t.1, 0))⁻¹ - 1) =O[𝓝 (x, 0)] Prod.snd

section
variable {α : Type} {l : Filter α}

def Suds (l : Filter α) (t : α → ℝ) (g : α → Mat n) : Prop :=
  ∃ k : ℕ, g =O[l] (fun a => t a ^ k) ∧ (fun a => (g a)⁻¹) =O[l] (fun a => t a ^ k)

open scoped ComplexOrder in
structure Spindrift (l : Filter α) (B : Pairing n) (m : n → ℤ) (N : Mat n)
    (M : Groups.MHS n) (L : α → Filtration n)
    (z : α → ℂ) (t : α → ℝ)
    (F : α → Filtration n) (R : Mat n) : Prop where
  scale : Suds l t (brine m ∘ t)
  unipotent : Suds l t (fun a => exp (z a • N))
  scaled : Tendsto
    (fun a => brine m (t a) * exp (z a • N) * (brine m (t a))⁻¹) l
    (𝓝 (exp (Complex.I • rim m N)))
  sand : ConvergesByGauges l (fun a => push (brine m (t a)) (L a)) (sand m M)
  perturb :
    ∃ (A : α → Mat n) (k : ℕ),
      (fun a => A a - 1) =O[l]
        (fun a => t a ^ k * Real.exp (-2 * Real.pi * t a)) ∧
      ∀ᶠ a in l, F a = push (A a) (push (exp (z a • N)) (L a))
  pearl_lim : ConvergesByGauges l (fun a => push (brine m (t a)) (F a)) (pearl m N M)
  gr (p) : Tendsto
    (fun a => brine m (t a) * B.gr (F a) p * (brine m (t a))⁻¹) l
    (𝓝 (R⁻¹ * B.gr (push R (pearl m N M)) p * R))
  weil : Tendsto
    (fun a => brine m (t a) * B.C (F a) * (brine m (t a))⁻¹) l
    (𝓝 (R⁻¹ * B.C (push R (pearl m N M)) * R))

  metric : Tendsto
    (fun a => ((brine m (t a))⁻¹)ᴴ * B.H (F a) * (brine m (t a))⁻¹) l
    (𝓝 (Rᴴ * B.H (push R (pearl m N M)) * R))
  frames : ∃ C : ℝ, ∀ᶠ a in l, ∀ V : Mat n,
    Vᴴ * B.H (F a) * V = 1 →
    ‖brine m (t a) * V‖ + ‖(brine m (t a) * V)⁻¹‖ ≤ C
end

section
variable {α : Type}

/-- Uniform bounded ratio in both directions. -/
def Calm (l : Filter α) (r : α → Mat n) : Prop :=
  (∀ᶠ a in l, IsUnit (r a)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in l, ‖r a‖ ≤ C ∧ ‖(r a)⁻¹‖ ≤ C

/-- Bounds using the chapter's moving frames. -/
def Steady (l : Filter α) (B : Pairing n)
    (m : n → ℤ) (F : α → Filtration n)
    (t k : α → ℝ) : Prop :=
  ∀ d : α → n → ℝ, (∀ᶠ a in l, ∀ i, 0 < d a i) →
    (∀ i, (fun a => d a i) =Θ[l] (fun a => k a ^ (-(m i:ℝ)/2))) →
    let D := fun a => diagonal fun i => (d a i : ℂ)
    Calm l (fun a => brine m (t a) * D a) ∧
      ∃ C : ℝ, ∀ᶠ a in l, ∀ V : Mat n,
        Vᴴ * B.H (F a) * V = 1 →
        ‖(D a)⁻¹ * V‖ + ‖((D a)⁻¹ * V)⁻¹‖ ≤ C
end

structure CoverCosts (N : Mat n) (f : X → ℂ → Filtration n)
    (B : Pairing n) (m : n → ℤ) (x : X)
    (M : X → Groups.MHS n) : Prop where
  lower (i j) : -2 < m i - m j → N i j = 0
  skew : B.Skew N
  invertible_weight (t : ℝ) : 0 < t → IsUnit (brine m t)
  vanish (i j) : m i + m j < 0 → B.Q i j = 0
  dual (i j) : 0 < m i + m j → B.Q⁻¹ i j = 0
  perfect : IsUnit (salinity m B.Q)
  convergence : Tendsto
    (fun t => ((brine m t)⁻¹)ᴴ * B.Q * (brine m t)⁻¹) atTop
    (𝓝 (salinity m B.Q))
  extend : Spray N f x M
  rises : ∃ R, Swell m B (pearl m N (M x)) R ∧
    ∀ {α : Type} (l : Filter α) (y : α → X) (z : α → ℂ) (k : α → ℝ) (c : ℝ),
      Tendsto y l (𝓝 x) → Tendsto k l atTop → 0 < c →
      Tendsto (fun a => (z a).im / k a) l (𝓝 c) →
      (fun a => (z a).re) =O[l] (fun _ => (1:ℝ)) →
      let F := fun a => f (y a) (z a)
      let t := fun a => (z a).im
      Spindrift l B m N (M x) (fun a => (M (y a)).F) z t F R ∧ Steady l B m F t k

end Foam

open Foam

/-- The rescaled Hodge metric at a cusp (*Arithmetic estimates* Sec L5a). -/
class Froth : Prop where
  shoal
      {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
      {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {T : Mat n}
      {f : X → ℂ → Filtration n} {r : ℝ} {x : X}
      {M : X → Groups.MHS n} {m : n → ℤ} :
    Surf B 0 T r f x → (∀ᶠ y in 𝓝 x, Limit 0 T (f y) (M y)) →
    (∀ k v, v ∈ (M x).W k ↔ ∀ i, k < m i → v i = 0) →
    CoverCosts (OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.logarithm T) f B m x M

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
