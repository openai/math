module

public import OAI.NumberTheory.Transcendence.Shared.MatrixBlocks
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Uniformity
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Detector kit

Prior to Taylor estimates and masks/algebraic moves. The sheet frames have
a finite group of allowable re-labelings. The moduli data of such a frame
descend: its invariant moments come from R. At the cusp we can also read
the marked label eta.

TaylorRule asks to produce Taylor data from analytic and tensor inputs.
ReachRule asks for spreading views from the complex generic fibers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector

open Polynomial Matrix Path.Homotopic.Quotient Filter
open scoped Topology

variable {A : Base} {L : Line A} {n : Type} [DecidableEq n] [Fintype n]

namespace Frames

variable {o : L.Anchor}

def OnDisks (f : Frames o n)
    (P : L.U o.b → (ℂ → Matrix n n ℂ) → Prop) : Prop :=
  ∀ ⦃z⦄ (p : o.Way z) ⦃r : ℝ⦄, 0 < r → Metric.ball (z:ℂ) r ⊆ L.U o.b →
    ∃ f₀ : ℂ → Matrix n n ℂ,
      (∀ ⦃w : L.U o.b⦄, (w:ℂ) ∈ Metric.ball (z:ℂ) r → P w f₀) ∧
      ∀ ⦃w : L.U o.b⦄ (l : Path z w),
        (∀ t, (l t:ℂ) ∈ Metric.ball (z:ℂ) r) →
        f₀ w = (f (p.trans (.mk l))).val

/-- Frames analytic. -/
def Holo (f : Frames o n) :=
  f.OnDisks (fun w f₀ => ∀ i j, DifferentiableAt ℂ (fun x => f₀ x i j) (w:ℂ))

/-- Connection equation. -/
def Along (f : Frames o n) (G : Matrix n n L.R) :=
  f.OnDisks (fun w f₀ => ∀ i j, HasDerivAt (fun x => f₀ x i j)
    ((G.map (L.eval o.b w) * f₀ w) i j) (w:ℂ))

def Trips (f : Frames o n) :=
  ∀ ⦃z⦄ (p p' : o.Way z) ⦃w⦄ (l : Path.Homotopic.Quotient z w),
    (f (p.trans l))⁻¹ * f (p'.trans l) = (f p)⁻¹ * f p'

end Frames

/-- A path is within some clear radius. -/
def Near {b : A.Pt} {z w : L.U b} (p : Path z w) : Prop :=
  ∃ r : ℝ, L.Clear b r ∧ ∀ t, ‖(p t:ℂ)‖ < r

structure Core (L : Line A) (T y : Type) where
  G : Matrix (T ⊕ y) (T ⊕ y) L.R
  probe : ℕ → T ⊕ y → A.B

variable {T y : Type}

def Core.Easy (d : Core L T y) : Prop :=
  ∃ S : Submodule O A.B, S.FG ∧ 1 ∈ S ∧
    ∀ j i, d.probe j i ∈ S ^ (j+1)

variable [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]

structure Core.Works (d : Core L T y) (v : View L T y) : Prop where
  along : Frames.Along v.f d.G
  trips : Frames.Trips v.f
  cusp ⦃z⦄ (p : Path v.o.z z) (hp : Near p) :
    HasSum (fun k => (z:ℂ)^k • (v.o.b ∘ d.probe k))
      ((v.f (.mk p)).val *ᵥ fun i => (v.eta i:ℂ))

/-! ## Taylor budgets interface -/

def MonicRoot (good : View L T y → Prop) (q : ℕ) [NeZero q] : Prop :=
  ∃ f : Polynomial L.R, f.Monic ∧
    ∀ v, good v → ∀ ⦃z⦄ (p : v.o.Way z) (i j : Label T y q),
      eval₂ (L.eval v.o.b z) ((v.sheet q p).val i j) f = 0 ∧
      eval₂ (L.eval v.o.b z) ((v.sheet q p)⁻¹.val i j) f = 0

/-- Rationality of multiply (idempotent basis), diagonal, and add tensors. -/
def AddTable (good : View L T y → Prop) (q : ℕ) [NeZero q] : Prop :=
  ∀ i j k : Label T y q, ∃ μ δ add : L.R, ∀ v, good v → ∀ ⦃z⦄ (p : v.o.Way z),
    let s := v.sheet q p
    L.eval v.o.b z μ = ∑ h, s.val i h * s⁻¹.val h j * s⁻¹.val h k ∧
    L.eval v.o.b z δ = ∑ h, s⁻¹.val h i * s.val j h * s.val k h ∧
    L.eval v.o.b z add = ∑ g, ∑ h, s.val i (g+h) * s⁻¹.val g j * s⁻¹.val h k

class TaylorRule : Prop where
  core {A : Base} {L : Line A} {T y : Type}
    [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
    (good : View L T y → Prop)
    (nonempty : ∀ b : A.Pt, ∃ v, good v ∧ v.o.b = b)
    (high : ∃ v, good v ∧ v.o.b.emb = algebraMap qbar ℂ ∧ v.o.b.coord = 1 ∧ v.Spans)
    (d : Core L T y) (easy : d.Easy) (h : ∀ v, good v → d.Works v) :
    ∃ (S : Submodule O L.R), S.FG ∧ 1 ∈ S ∧
      ∃ (k : ℕ) (s : Shuttle L (T ⊕ y)), s.Allowed S k 1 ∧
        ∀ v, good v → s.Continues v.f
  sheets {A : Base} {L : Line A} {T y : Type}
    [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
    (good : View L T y → Prop)
    (nonempty : ∀ b : A.Pt, ∃ v, good v ∧ v.o.b = b)
    (monic : ∀ q [NeZero q], MonicRoot good q)
    (add : ∀ q [NeZero q], AddTable good q)
    (holo : ∀ v, good v → ∀ q [NeZero q], Frames.Holo (v.sheet q)) :
    ∃ (S : Submodule O L.R), S.FG ∧ 1 ∈ S ∧
      ∃ k : ℕ, ∀ (q : ℕ) [NeZero q], ∃ s : Shuttle L (Label T y q),
        s.Allowed S k q ∧ ∀ v, good v → s.Continues (v.sheet q)

/-! ## Moment kit -/

def flagGroup (T y : Type) [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
    (q : ℕ) : Subgroup (GL (T ⊕ y) (ZMod q)) where
  carrier := {g | g.val.toBlocks₂₁ = 0}
  one_mem' := toBlocks₂₁_one
  mul_mem' hg hh := toBlocks₂₁_mul_zero hg hh
  inv_mem' hg := toBlocks₂₁_units_inv hg

abbrev Twist (T y : Type) [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
    (q : ℕ) := ↥(flagGroup T y q)

instance {q : ℕ} : DecidablePred (· ∈ flagGroup T y q) :=
  fun g => inferInstanceAs (Decidable (g.val.toBlocks₂₁ = 0))

abbrev turn {q : ℕ} (g : Twist T y q) (h : Label T y q) : Label T y q :=
  g.val.val *ᵥ h

structure Factor (I : Type) where
  idx : I
  lab : I
  neg : Bool

def Factor.eval {q : ℕ} [NeZero q] (a : Factor (Label T y q))
    (s : GL (Label T y q) ℂ) (g : Twist T y q) : ℂ :=
  if a.neg then s⁻¹.val (turn g a.lab) a.idx else s.val a.idx (turn g a.lab)

def word {q : ℕ} [NeZero q] (l : List (Factor (Label T y q)))
    (s : GL (Label T y q) ℂ) (g : Twist T y q) : ℂ :=
  (l.map fun a => a.eval s g).prod

abbrev View.mark (v : View L T y) (q : ℕ) : Label T y q :=
  fun i => v.eta i

/-- Laurent series. -/
structure Ray (A : Base) where
  pole : ℕ
  c : ℕ → A.B

def Ray.Shows (r : Ray A) (b : A.Pt) (z x : ℂ) : Prop :=
  HasSum (fun j => z^j * b (r.c j)) (z^r.pole * x)

def Ray.Easy (r : Ray A) (S : Submodule O A.B) : Prop :=
  ∃ K d : ℕ, 0 < d ∧ ∀ j, (d : A.B) * r.c j ∈ S ^ (j+K)

structure Cog (L : Line A) (T y : Type) (q : ℕ) where
  moments : List (Factor (Label T y q)) → L.R
  ray : Label T y q → Ray A

structure Cog.Works {q : ℕ} [NeZero q] (d : Cog L T y q) (v : View L T y) : Prop where
  holo : Frames.Holo (v.sheet q)
  moments (l) ⦃z⦄ (p : v.o.Way z) :
    L.eval v.o.b z (d.moments l) = ∑ g, word l (v.sheet q p) g
  ray (i) ⦃z⦄ (p : Path v.o.z z) (hp : Near p) :
    (d.ray i).Shows v.o.b z ((v.sheet q (.mk p)).val i (v.mark q))

structure Kit (L : Line A) (T y : Type) where
  core : Core L T y
  cog (q : ℕ) [NeZero q] : Cog L T y q

structure Kit.Works (d : Kit L T y) (v : View L T y) : Prop where
  core : d.core.Works v
  cog (q : ℕ) [NeZero q] : (d.cog q).Works v

structure Kit.Easy (d : Kit L T y) : Prop where
  core : d.core.Easy
  cog : ∃ S : Submodule O A.B, S.FG ∧ 1 ∈ S ∧
    ∀ (q : ℕ) [NeZero q] i, ((d.cog q).ray i).Easy S

def Kit.For (d : Kit L T y) (P : Pack n) (t : ℂˣ) (J : Matrix T n A.B) :
    View L T y → Prop :=
  fun v => d.Works v ∧ v.Reads P t J

def HighAt (good : View L T y → Prop) (b : A.Pt) : Prop :=
  ∃ v, good v ∧ v.o.b = b ∧ v.Spans

/-! ## Spreading -/

/-- Values with anchor available as a parameter by equality. -/
abbrev View.eval (v : View L T y) {o : L.Anchor} (h : v.o = o) :
    Frames o (T ⊕ y) := h ▸ v.f

structure Pin (L : Line A) (T y : Type)
    [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y] where
  o : L.Anchor
  w : L.U o.b
  seed : GL (T ⊕ y) ℂ

abbrev Pin.code (x : Pin L T y) :
    (A.B → ℂ) × ℂ × ℂ × GL (T ⊕ y) ℂ :=
  (x.o.b, x.o.z, x.w, x.seed)

instance : TopologicalSpace (Pin L T y) :=
  TopologicalSpace.induced Pin.code inferInstance

def Reached (d : Kit L T y) (x : Pin L T y) : Prop :=
  ∀ p : x.o.Way x.w, ∃ v : View L T y, ∃ h : v.o = x.o,
    d.Works v ∧ v.Spans ∧ v.eval h p = x.seed

/-- The reachability relation is closed and locally bounded. -/
def ReachRule : Prop :=
  ∀ {A : Base} {L : Line A} {T y : Type}
    [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
    (d : Kit L T y),
    (∀ q [NeZero q], MonicRoot d.Works q) →
      IsClosed {x | Reached d x} ∧
      ∀ x : Pin L T y, ∃ C : ℝ, ∀ᶠ x' in 𝓝 x, Reached d x' →
        ∃ v : View L T y,
          v.o = x'.o ∧ d.Works v ∧ v.Spans ∧
          v.F.val = x'.seed.val.toBlocks₁₁ ∧ v.Small C

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
