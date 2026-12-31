module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs

/-!
# Window onto a tariff

Engine geometry input. At a sector the through-links after the optional
normal comparison feed two (or one) unfolded trajectories, through
the specified number of levels. Precision is requested in root
temperature units, so at total recut offset `k * log q` we include
the corresponding cooling `q⁻¹ ^ k`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open MeterTree Digit FieldSetup Real

/-- One or two lanes. -/
abbrev Lane (pair : Bool) := { b : Bool // b ≤ pair }
def left (pair : Bool) : Lane pair := ⟨false, Bool.false_le _⟩
def right {pair} (hp : pair = true) : Lane pair := ⟨true, by simp [hp]⟩

/-- Tariff, excluding the known normal read (rank) but additionally
recording limiting sums of insertion prices (`price`). -/
structure Receipt (b : ℕ) (pair : Bool) where
  read : Lane pair → Tape b ℕ
  loss : Lane pair → Tape b ℝ
  price : Lane pair → ℝ
  normalLoss : ℝ

/-- Window multiplier used to request trajectory precision. -/
def buffer (b : ℕ) (q rise : ℝ) : ℝ := 100 * (2*b+1) * q * rise

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
  {b : ℕ} {pair : Bool}

/-- Geometry at a sector of the input trajectories, at some recut.
`v` is sector coordinate plus recut; phase is `m`. -/
def Sector (D L : ℕ) (a : ℚ) (rank : ℕ) (X : Lane pair → Traj p ι)
    (f : Receipt b pair) (depth need : ℝ) (v : ℝ) (m : ℤ) : Prop :=
  let q := (p.val:ℝ)^D
  let x (l : Lane pair) (k : ℕ) := (X l).M (v + k * log q)
  let w (k : ℕ) := exp (-v) * q⁻¹ ^ k
  ∃ Y : Lane pair → ℕ → Fr p ι,
    (∀ l, Trajectory D L m (f.read l) (f.loss l) (Y l)) ∧
    (pair = false → ∀ k ≤ L, ∀ l, Like (need * w k) (x l k) (Y l k)) ∧
    (∀ h k, k ≤ L →
      Link (depth * w k) (need * w k) a
        (x (left pair) k) (x (right h) k) (Y (left pair) k) (Y (right h) k)
        rank (phase p D m k * f.normalLoss))

/-- Geometry for one slab, root recuts taken through R. -/
def Window (D L : ℕ) (a : ℚ) (rank : ℕ) (X : Lane pair → Traj p ι)
    (f : Receipt b pair) (depth need R : ℝ) (w : Slab) : Prop :=
  ∀ v ∈ Set.Ioc (-logP p) R, ∀ m, w.Hit p m v →
    Sector D L a rank X f depth need v m

/-- Price-side conditions for a slab. Arguments `budget` (on T-scale)
and `gap` (normal) include any overall bid multiplier. -/
structure Audit (q K : ℝ) (run : Bool) (budget gap : ℝ)
    (w : Slab) (f : Receipt b pair) : Prop where
  unary (h : pair = false) : f.normalLoss = 0
  normal : 0 ≤ f.normalLoss ∧ exp w.stop * f.normalLoss ≤ gap
  read (h : run = true) (l path j) : f.read l path j ≤ K
  loss (h : run = true) (l path j) :
    0 ≤ f.loss l path j ∧ exp w.stop * f.loss l path j ≤ budget / 10
  tally (h : run = true) (l) (n : ℕ) :
    |f.price l - MeterTree.tally q n (f.loss l)| ≤ 2⁻¹ ^ n * K * budget

lemma Window.shorter {D L : ℕ} {a : ℚ} {rank} {X : Lane pair → Traj p ι}
    {f : Receipt b pair} {depth need R : ℝ} {w}
    (h : Window D L a rank X f depth need R w)
    {R'} (hR : R' ≤ R) {L'} (hL : L' ≤ L) :
    Window D L' a rank X f depth need R' w := by
  intro v hv m hm
  obtain ⟨Y, ht, hl, hr⟩ := h v ⟨hv.1, hv.2.trans hR⟩ m hm
  refine ⟨Y, ?_, fun g k hk => hl g k (hk.trans hL), fun g k hk => hr g k (hk.trans hL)⟩
  intro l hpos
  obtain ⟨n, W, e, hz, hk⟩ := ht l (hpos.trans_le hL)
  exact ⟨n, W, e, hz, fun k hk' => hk k (hk'.trans_le hL)⟩

open Matrix Period
open scoped Matrix.Norms.Operator

/-- Fixed ratios, for brushes. -/
abbrev Hues (pair : Bool) (ι : Type) := Lane pair → Lane pair → Matrix ι ι ℝ

def Hues.Faint (B : ℝ) (h : Hues pair ι) : Prop := ∀ i j, ‖h i j‖ ≤ B

/-- Uniform guards. `R` through all recut shifts; `D` bill duration
(depth in temperature units); `B` thickness bound before padding. -/
structure Envelope (R D B : ℝ) (h : Hues pair ι) (X : Lane pair → Traj p ι) : Prop where
  sane (l) (j : ℝ) (hj : j ∈ Set.Icc 0 R) : ((X l).shift j).Sane
  real (l l') : ((X l).Λ.real * (X l').Λ.real⁻¹).val = h l l'
  away (l l') (q : ℕ) [Fact q.Prime] (hne : q ≠ p.val) :
    Period.lat ((X l).Λ.fin q) = Period.lat ((X l').Λ.fin q)
  guards : ∃ g b : GL ι ℚ_[p.val], ∀ l,
    ((X l).Λ.atP g).Thick B ∧ ((X l).Λ.atP b).Thick B ∧
    ∀ j ∈ Set.Icc (0:ℝ) R, Fr.Bounds g b ((X l).shift j).M D

lemma Window.weaken {D L : ℕ} {a : ℚ} {rank} {X : Lane pair → Traj p ι}
    {f : Receipt b pair} {depth need R : ℝ} {w}
    (h : Window D L a rank X f depth need R w)
    {depth' need'} (hd : pair = true → depth' ≤ depth) (hn : need' ≤ need) :
    Window D L a rank X f depth' need' R w := by
  intro v hv m hm
  have pos (k : ℕ) : 0 ≤ exp (-v) * ((p.val:ℝ)^D)⁻¹ ^ k := by positivity
  obtain ⟨Y, ht, hl, hr⟩ := h v hv m hm
  refine ⟨Y, ht, fun g k hk l => (hl g k hk l).mono ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right hn (pos _)
  intro g k hk
  obtain ⟨C, H, C', H', hs, h1, h2, h3, h4⟩ := hr g k hk
  have h5 := mul_le_mul_of_nonneg_right (hd g) (pos k)
  have h6 := mul_le_mul_of_nonneg_right hn (pos k)
  exact ⟨C, H, C', H', hs, h1.mono h5, h2.mono h5, h3.mono h6, h4.mono h6⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Engine
