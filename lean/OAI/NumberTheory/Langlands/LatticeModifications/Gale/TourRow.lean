module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform

/-!
# Gale core row certificate

The lower thesis `RowAPI` provides a warming construction at each row
in the sweep. A row carries a trajectory and a vote on voltages. Its
warming gives a family (indexed by a cofinal grid) of points in the
calibrated domain of the potential. It specifies comparisons/translations
of this warming: from a plain warming at the given site, to one per
canopy, and from the latter to one on a meromorphic arc forming a
motion.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Filter Set Real

variable {p : Nat.Primes} {ι : Type} [Fintype ι]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {l : S.Scope p}

open Digit FieldSetup

/-- Five transports: two points on respective tiny moves, to starts
of two affine chords meeting at t, then a final tiny move on the
right (for an extra suffix of the ribbon). -/
def Zig {α : Type} (G : α → Prop) (T : α → α → Prop)
    (A : (ℝ → α) → Prop) (t : ℝ) (x y : α) : Prop :=
  G x ∧ G y ∧ ∃ z : α, ∃ b c : ℝ → α,
    G z ∧ (∀ s ∈ Icc (-1) 2, G (b s)) ∧ (∀ s ∈ Icc (-1) 2, G (c s)) ∧
    T x (b 0) ∧ T z (c 0) ∧ T z y ∧ A b ∧ A c ∧ b t = c t

/-- Shared bounds/settings across all rows. -/
structure World where
  K : ℝ
  N : ℕ
  H : ℝ
  B : ℝ
  P : ℝ
  C : ℝ
  err : ℝ

def World.t (W : World) (r : ℝ) := r / (W.B * W.H)

structure World.Ok (W : World) : Prop where
  B : 1 ≤ W.B
  H : 0 < W.H
  P : W.P ∈ Icc 0 (W.B * W.H)
  C : 0 < W.C
  err : 0 < W.err

variable (W : World)

/-- Speed, dilations. -/
structure Slice where
  m : Micro
  amp : ℝ
  shift : ℝ

namespace Grid

open AlgebraicGeometry.Langlands

variable [DecidableEq ι]

abbrev bot (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  Period.uniform p ι ^ n

def env (p : Nat.Primes) (Λ : Period ι) (n : ℕ) : Traj.Env p ι :=
  ⟨Λ, (bot p ι n)⁻¹, bot p ι n⟩

abbrev Seat (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  Warm p (Period.Rel (bot p ι n)⁻¹ (bot p ι n))

variable {n : ℕ} (a : Slice)

structure Good (base : ℝ) (z : Traj p ι) (x : Seat p ι n) : Prop where
  sane : z.Sane
  bounded : z.Bounded a.m.coarse
  holds : (env p z.Λ n).Holds a.m z x (a.m.offsets W.H)
    (a.amp * a.m.long W.H) (a.amp * a.m.short W.H)
  deviation : |x.moment - base| ≤ W.C * W.H * exp (-a.shift)

def Tiny (t : ℝ) (x y : Seat p ι n) :=
  x.Tiny y (a.m.M ^ 60 * W.H) ((a.m.M ^ 700)⁻¹ * t)

def Aff (x : ℝ → Seat p ι n) :=
  Warm.Affine x (Icc (-1) 2)

structure Slide (base : ℝ) (z : Traj p ι) (r price : ℝ) (x y : Seat p ι n) : Prop where
  zig : Zig (Good W a base z) (Tiny W a (W.t r)) Aff (W.t r) x y
  fare : |y.moment - x.moment - price| ≤ exp (-a.shift) * (W.err * r)

def Same (x y : Seat p ι n) :=
  Set.EqOn x.upper y.upper (slit p) ∧ Set.EqOn x.lower y.lower (slit p)

open scoped Berk

structure Drift (X : Sheet p) (paths : X.Pt → Traj p ι)
    (y : ∀ n, X.Pt → Seat p ι n) : Prop where
  period (x : Berk X.A) : ∃ Λ, ∀ᶠ z in x.cn (K p), (paths z).Λ = Λ
  uniform (z : X.Pt) : ∃ U ∈ nhds z, ∀ᶠ n in atTop, ∀ z' ∈ U, Same (y n z') (y n z)
  arc (s : Study (K p)) {V : Set (BLine (K p))} (ho : IsOpen V) (hs : V ⊆ s.region)
    (pull : K p → X.Pt)
    (reg : ∀ b : Ban (K p) X.A, s.RegOn V (fun t => Ban.eval (pull t) b))
    {Λ} (hΛ : ∀ t, BLine.pt t ∈ V → (paths (pull t)).Λ = Λ) :
    ∀ᶠ n in atTop, MovesOn s V (fun t => (y n (pull t)).upper) ∧
      MovesOn s V (fun t => (y n (pull t)).lower)

end Grid

open Grid

/-- One row. -/
structure Song (l : S.Scope p) where
  q : l.Quake
  side : Bool
  d : S.Dial
  b : S.clock.Summand
  slice : Slice

namespace Song

variable (s : Song l)

abbrev Site := s.q.Site s.side
abbrev Axis := S.Idx s.b

def path (x : s.Site) : Traj p s.Axis :=
  x.path s.d s.b s.slice.shift

def price (ξ : S.clock.Panel → ℝ) :=
  exp (-s.slice.shift) * ∑ i, voice S s.b s.d.color i * ξ i

def Accept (x : s.Site) := (s.path x).Bounded W.K

/-- Row certificate: warming data and transport properties. -/
structure Method where
  base : ℝ
  plain : ∀ n, s.Site → Seat p s.Axis n
  canopy {D : Type} (x : D → s.Site) (c : Canopy fun d => (x d).string) :
    ∀ n, D → Seat p s.Axis n
  plain_good (x : s.Site) : s.Accept W x →
    ∀ᶠ n in atTop, Good W s.slice base (s.path x) (plain n x) ∧ (plain n x).moment = base
  canopy_slide {D : Type} {x : D → s.Site} {c : Canopy fun d => (x d).string}
      (hc : c.Good W.P W.N) (d : D) (hd : s.Accept W (x d)) :
    ∀ᶠ n in atTop, Slide W s.slice base (s.path (x d)) W.P (s.price (c.volt d))
      (plain n (x d)) (canopy x c n d)
  trace {D : Type} {x : D → s.Site} {c : Canopy fun d => (x d).string}
      (hc : c.Good W.P W.N) {r} (hr : r ∈ Icc 0 W.P)
      (X : Sheet p) {f ξ} (ha : c.Accent X W.P r W.N f ξ)
      (hb : ∀ z, s.Accept W (x (f z)))
      (hl : ∀ z z', (x (f z)).label = (x (f z')).label) :
    ∃ y : ∀ n, X.Pt → Seat p s.Axis n,
      Drift X (fun z => s.path (x (f z))) y ∧
      (∀ᶠ n in atTop, ∀ z, Good W s.slice base (s.path (x (f z))) (y n z)) ∧
      ∀ z, ∀ᶠ n in atTop, Slide W s.slice base (s.path (x (f z))) r (s.price (ξ z))
        (canopy x c n (f z)) (y n z)

def row (q : l.Quake) (side : Bool) (t : S.clock.Color)
    (j : LeafJob S.chassis) (r : j.Row) : Song l where
  q := q
  side := side
  d := S.dial t (S.chassis.variant j.m j.l r)
  b := S.chassis.summand j.m j.l r
  slice := ⟨j.m, j.amp, j.shift r⟩

end Song

/-- Row thesis. Threshold may depend on chip, but certificate constants
do not. -/
class RowAPI : Prop where
  method {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} (l : S.Scope p)
      (K : ℝ) (N : ℕ) (B : ℝ) (hB : 1 ≤ B) (err : ℝ) (he : 0 < err) :
    ∃ C : ℝ, 0 < C ∧ ∃ θ : Chip → ℝ, ∀ H : ℝ, 0 < H → ∀ P ∈ Icc 0 (B * H),
      ∀ (q : l.Quake) (side : Bool) (t : S.clock.Color)
        (j : LeafJob S.chassis) (r : j.Row),
        t ∈ closure {x | Ordered p q.shape side x} →
        ‖t‖ ≤ K →
        θ j.x ≤ j.m.M →
        Nonempty ((Song.row q side t j r).Method ⟨K, N, H, B, P, C, err⟩)

namespace Zig

variable {α : Type} {G : α → Prop} {T : α → α → Prop}
  {A : (ℝ → α) → Prop} {t : ℝ} {x y : α}

lemma estimate (h : Zig G T A t x y) (f : α → ℝ) (δ : ℝ)
    (ht : ∀ x y, G x → G y → T x y → |f x - f y| ≤ δ)
    (ha : ∀ b, (∀ s ∈ Icc (-1) 2, G (b s)) → A b → |f (b 0) - f (b t)| ≤ δ) :
    |f x - f y| ≤ 5 * δ := by
  obtain ⟨hx, hy, z, b, c, hz, hb, hc, tb, tc, ty, ab, ac, eq⟩ := h
  have h0 : (0:ℝ) ∈ Icc (-1) 2 := by constructor <;> norm_num
  rw [abs_le]
  constructor <;> linarith only [congrArg f eq,
    abs_le.mp (ht _ _ hx (hb _ h0) tb), abs_le.mp (ht _ _ hz (hc _ h0) tc),
    abs_le.mp (ht _ _ hz hy ty), abs_le.mp (ha _ hb ab), abs_le.mp (ha _ hc ac)]

lemma mono {G' T' A'} (h : Zig G T A t x y)
    (g : ∀ x, G x → G' x) (t' : ∀ x y, T x y → T' x y) (a : ∀ b, A b → A' b) :
    Zig G' T' A' t x y := by
  obtain ⟨hx, hy, z, b, c, hz, hb, hc, tb, tc, ty, ab, ac, eq⟩ := h
  exact ⟨g _ hx, g _ hy, z, b, c, g _ hz, fun s hs => g _ (hb s hs),
    fun s hs => g _ (hc s hs), t' _ _ tb, t' _ _ tc, t' _ _ ty, a _ ab, a _ ac, eq⟩

lemma prod {I : Type} {β : I → Type} {G : ∀ i, β i → Prop}
    {T : ∀ i, β i → β i → Prop} {A : ∀ i, (ℝ → β i) → Prop}
    {x y : ∀ i, β i}
    (h : ∀ i, Zig (G i) (T i) (A i) t (x i) (y i)) :
    Zig (α := ∀ i, β i) (fun x => ∀ i, G i (x i)) (fun x y => ∀ i, T i (x i) (y i))
      (fun b => ∀ i, A i (fun s => b s i)) t x y := by
  choose z b c hz hb hc tb tc ty ab ac eq using fun i => (h i).2.2
  exact ⟨fun i => (h i).1, fun i => (h i).2.1, z, fun s i => b i s, fun s i => c i s, hz,
    fun s hs i => hb i s hs, fun s hs i => hc i s hs, tb, tc, ty, ab, ac, funext eq⟩

end Zig

namespace World.Ok

variable {W} {r : ℝ} (h : W.Ok)
include h

lemma B_pos : 0 < W.B := zero_lt_one.trans_le h.B
lemma budget : 0 < W.B * W.H := mul_pos h.B_pos h.H

lemma t_eq (r : ℝ) : W.t r * (W.B * W.H) = r :=
  div_mul_cancel₀ r h.budget.ne'

lemma t_mem (hr : r ∈ Icc 0 W.P) : W.t r ∈ Icc 0 1 :=
  ⟨div_nonneg hr.1 h.budget.le, (div_le_one h.budget).mpr (hr.2.trans h.P.2)⟩

lemma mul_t_le (hr : r ∈ Icc 0 W.P) : W.H * W.t r ≤ r := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h.H.le h.B) (h.t_mem hr).1).trans
    (h.t_eq r).le

end World.Ok

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
