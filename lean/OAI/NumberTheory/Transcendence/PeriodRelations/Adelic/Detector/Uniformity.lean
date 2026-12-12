module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Lines
public import Mathlib.Topology.Homotopy.Path

/-!
# Variable detector interface for the Key argument

Internal to P2. Modeled on §§detector and station, and on old Measurement
(especially M, L), with simplifications like:

* single probe;
* rational base line;
* arbitrary target rank T (actual point space may be smaller);
* Laurent masks up to a pole;
* arithmetic budget by modules of finite type, no house estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector

open Polynomial Filter
open scoped Topology

open Matrix Path.Homotopic.Quotient

variable {A : Base}

section Taylor

/-- Pair of Taylor tables at ordinary points (transport and inverse). -/
structure Shuttle (L : Line A) (n : Type) where
  go : ℕ → Matrix n n L.R
  back : ℕ → Matrix n n L.R

/-- Budget. S of finite type, rate k fixed. Budget level q>0 (q=1 for dR).
Common denominators to order t cost O((1+log q)·t) plus a q-dependent startup.
Degree/pole orders (gas) O(j) through order j, plus startup. -/
def Shuttle.Allowed {L : Line A} {n : Type}
    (s : Shuttle L n) (S : Submodule O L.R) (k q : ℕ) : Prop :=
  ∃ k₀ : ℕ, ∀ t : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ (q+1)^(k*t+k₀) ∧
    ∀ j ≤ t, ∀ r c : n,
      (d:L.R) * s.go j r c ∈ S ^ (k*j+k₀) ∧
      (d:L.R) * s.back j r c ∈ S ^ (k*j+k₀)

variable {L : Line A}

/-- Routes from anchor. -/
abbrev Line.Anchor.Way (o : L.Anchor) (z : L.U o.b) :=
  Path.Homotopic.Quotient o.z z

abbrev Frames (o : L.Anchor) (n : Type) [DecidableEq n] [Fintype n] :=
  ∀ ⦃z : L.U o.b⦄, o.Way z → GL n ℂ

/-- A frame is continued by the fixed Taylor tables on ordinary disks. -/
def Shuttle.Continues {o : L.Anchor} {n : Type} [DecidableEq n] [Fintype n]
    (s : Shuttle L n) (f : Frames o n) : Prop :=
  ∀ ⦃z w : L.U o.b⦄ (p : o.Way z) (l : Path z w) ⦃r : ℝ⦄,
    Metric.ball (z:ℂ) r ⊆ L.U o.b →
    (∀ t, dist (l t:ℂ) z < r) →
      let p' := Path.Homotopic.Quotient.trans p (Path.Homotopic.Quotient.mk l)
      HasSum (fun i => (((w:ℂ)-z)^i) • (s.go i).map (L.eval o.b z))
        (f p' * (f p)⁻¹).val ∧
      HasSum (fun i => (((w:ℂ)-z)^i) • (s.back i).map (L.eval o.b z))
        (f p * (f p')⁻¹).val

end Taylor

section View

variable (L : Line A) (T y : Type) [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]

/-- Labels at a level q. -/
abbrev Label (T y : Type) (q : ℕ) := T ⊕ y → ZMod q

/-- One detector view. `f` is comparison **on covectors**, columns,
from Betti to physical (dR), upper block triangular; upper block is
constant along the measuring line. `sheet` is a sheet frame matrix:
column h is physical coordinates of the h sheet basis vector. -/
structure View where
  o : L.Anchor
  f : Frames o (T ⊕ y)
  F : GL T ℂ
  block11 ⦃z⦄ (p : o.Way z) : (f p).val.toBlocks₁₁ = F.val
  block21 ⦃z⦄ (p : o.Way z) : (f p).val.toBlocks₂₁ = 0
  /-- Betti probe in the anchor frame. -/
  eta : T ⊕ y → ℤ
  sheet (q : ℕ) [NeZero q] : Frames o (Label T y q)
  change ⦃z⦄ (p p' : o.Way z) :
    ∃ g : GL (T ⊕ y) ℤ,
      (f p').val = (f p).val * g.val.map (algebraMap ℤ ℂ) ∧
      ∀ (q : ℕ) [NeZero q] (r h : Label T y q),
        (sheet q p').val r h =
          (sheet q p).val r (g.val.map (algebraMap ℤ (ZMod q)) *ᵥ h)

variable {L T y}

namespace View
variable (v : View L T y)

abbrev start : GL (T ⊕ y) ℂ := v.f (Path.Homotopic.Quotient.refl _)

/-- Anchor bound. -/
def Small (C : ℝ) : Prop :=
  (∀ i j, ‖v.start.val i j‖ ≤ C ∧ ‖v.start⁻¹.val i j‖ ≤ C) ∧
    ∀ i, |(v.eta i:ℝ)| ≤ C

/-- Continued probes span. -/
def Spans : Prop :=
  Submodule.span ℂ (Set.range (fun p : v.o.Way v.o.z =>
    (v.f p).val *ᵥ (fun i => (v.eta i:ℂ)))) = ⊤

/-- Pull back flat coordinates on points along J. -/
def rows {n : Type} (J : Matrix T n A.B) : Matrix T n ℂ :=
  v.F.valᵀ * J.map v.o.b

/-- Permutation matrix, translation by d times the probe mod q. -/
def shift {q : ℕ} (d : ZMod q) : Matrix (Label T y q) (Label T y q) ℂ :=
  Matrix.of fun h' h => if h' = (fun i => h i + d * v.eta i) then 1 else 0

end View
end View

section Hardware

variable (L : Line A) (T y : Type)

/-- Hardware for one level of the sheet bundle. -/
structure Gear (q : ℕ) where
  shuttle : Shuttle L (Label T y q)
  /-- Physical ops, spanning all diagonals in the sheet frame. -/
  diag : Label T y q → Label T y q → Matrix (Label T y q) (Label T y q) L.R
  /-- Physical ops spanning all moves supported over T. -/
  move : Label T y q → Label T y q → Matrix (Label T y q) (Label T y q) L.R
  pole : ℕ
  /-- Series of mask, multiplied by z^pole, at cusp. -/
  mask : ZMod q → ℕ → Matrix (Label T y q) (Label T y q) A.B
  /-- Common monic satisfied by both sheet frame and inverse frame entries. -/
  poly : Polynomial L.R
  monic : poly.Monic

variable {L T y} {q : ℕ}

/-- The support condition on flat moves. -/
abbrev Move {T y : Type} {q : ℕ} (r c : Label T y q) :=
  ∀ i, r (.inr i) = c (.inr i)

variable [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]

/-- Hardware literals (including explicit projecting of matrix units to ops
in physical coordinates). -/
structure Gear.Works [NeZero q] (g : Gear L T y q) (v : View L T y) : Prop where
  continues : g.shuttle.Continues (v.sheet q)
  roots ⦃z⦄ (p : v.o.Way z) (i j : Label T y q) :
    eval₂ (L.eval v.o.b z) ((v.sheet q p).val i j) g.poly = 0 ∧
    eval₂ (L.eval v.o.b z) ((v.sheet q p)⁻¹.val i j) g.poly = 0
  diag ⦃z⦄ (p : v.o.Way z) (i j r c : Label T y q) :
    let s := v.sheet q p
    (s⁻¹.val * (g.diag i j).map (L.eval v.o.b z) * s.val) r c =
      if r = c then s⁻¹.val r i * s.val j c else 0
  move ⦃z⦄ (p : v.o.Way z) (i j r c : Label T y q) :
    let s := v.sheet q p
    (s⁻¹.val * (g.move i j).map (L.eval v.o.b z) * s.val) r c =
      if Move r c then s⁻¹.val r i * s.val j c else 0
  cusp ⦃z⦄ (p : Path v.o.z z) (hp : ∀ t, ‖(p t:ℂ)‖ < 4*v.o.a) (d : ZMod q) :
    let s := v.sheet q (Path.Homotopic.Quotient.mk p)
    HasSum (fun k => (z:ℂ)^k • (g.mask d k).map v.o.b)
      ((z:ℂ)^g.pole • (s.val * v.shift d * s⁻¹.val))

variable (L T y)

/-- Detector hardware. -/
structure Hardware where
  probe : ℕ → T ⊕ y → A.B
  shuttle : Shuttle L (T ⊕ y)
  gear (q : ℕ) [NeZero q] : Gear L T y q

namespace Hardware
variable {L T y}

structure Works (g : Hardware L T y) (v : View L T y) : Prop where
  continues : g.shuttle.Continues v.f
  cusp ⦃z⦄ (p : Path v.o.z z) (hp : ∀ t, ‖(p t:ℂ)‖ < 4*v.o.a) :
    HasSum (fun k => (z:ℂ)^k • (v.o.b ∘ g.probe k))
      ((v.f (Path.Homotopic.Quotient.mk p)).val *ᵥ fun i => (v.eta i:ℂ))
  sheets (q : ℕ) [NeZero q] : (g.gear q).Works v

structure Budget (g : Hardware L T y) : Prop where
  probe : ∃ (S : Submodule O A.B), S.FG ∧ 1 ∈ S ∧
    ∃ k : ℕ, ∀ j i, g.probe j i ∈ S ^ (k * (j+1))
  mask : ∃ (S : Submodule O A.B), S.FG ∧ 1 ∈ S ∧
    ∃ k : ℕ, ∀ (q : ℕ) [NeZero q], ∃ K d : ℕ, 0 < d ∧
      ∀ a j r c, (d : A.B) * (g.gear q).mask a j r c ∈ S ^ (k*j + K)
  shuttle : ∃ (S : Submodule O L.R), S.FG ∧ 1 ∈ S ∧
    ∃ k, g.shuttle.Allowed S k 1
  gear : ∃ (S : Submodule O L.R), S.FG ∧ 1 ∈ S ∧
    ∃ k, ∀ (q : ℕ) [NeZero q], (g.gear q).shuttle.Allowed S k q

end Hardware
end Hardware

section Relate

variable {L : Line A} {T y : Type} [DecidableEq T] [Fintype T]
  [DecidableEq y] [Fintype y]
variable {n : Type} [DecidableEq n] [Fintype n]

/-- Rows suffice for reads on P (up to common scalar). -/
def View.Reads (v : View L T y) (P : Pack n) (t : ℂˣ)
    (J : Matrix T n A.B) : Prop :=
  ∃ R : Matrix T n ℚ, ∃ S : Matrix n T ℚ,
    v.rows J = (R.map (algebraMap ℚ ℂ)) *
      (t.val • (P v.o.b.emb v.o.b.coord).valᵀ) ∧ S * R = 1

/-- High readings (over standard endpoint). -/
def HasHigh (good : View L T y → Prop) : Prop :=
  ∀ o : L.Anchor, o.b.emb = algebraMap qbar ℂ → o.b.coord = 1 →
    ∃ v, good v ∧ v.o = o ∧ v.Spans

/-- Low readings: locally in horizontal parameter, pick bounded-anchor
views realizing a continuously varying row matrix. -/
def HasLow (good : View L T y → Prop) (J : Matrix T n A.B) : Prop :=
  ∃ E : Finset qbar, ∀ o : L.Anchor, L.Clear o.b (5*o.a) →
    ∃ (C : ℝ) (M : ℂ → Matrix T n ℂ) (U : Set ℂ),
      IsOpen U ∧ o.b.coord ∈ U ∧ ContinuousOn M U ∧
        ∀ o' : L.Anchor, o'.a = o.a → Set.EqOn o'.b.emb o.b.emb E → o'.b.coord ∈ U →
          ∃ v, good v ∧ v.o = o' ∧ v.rows J = M o'.b.coord ∧ v.Small C

/-- Measurable for a comparison. -/
def Detects (P : Pack n) : Prop :=
  ∃ (A : Base) (L : Line A) (T y : Type) (_ : DecidableEq T)
    (_ : Fintype T) (_ : DecidableEq y) (_ : Fintype y)
    (g : Hardware L T y) (J : Matrix T n A.B) (t : ℂˣ),
    A.Valid ∧ g.Budget ∧
    HasHigh (fun v => g.Works v ∧ v.Reads P t J) ∧
    HasLow (fun v => g.Works v ∧ v.Reads P t J) J

end Relate
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
