module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Panel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Stack.Filtered
public import OAI.NumberTheory.Langlands.Base.Transport

/-!
# Racks for graded transmission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

section

variable {D : Base}

abbrev Win (X : D.R.Bundle) (p : Nat.Primes) (a b : ℝ) :=
  Sb ((D.prime p).reduce a b X.obj)

abbrev sp (X : D.R.Bundle) (p : Nat.Primes) (a b : ℝ) : X.Cut → Win X p a b :=
  (D.prime p).canSpec.sp a b X

end

/-- A bundle family with staircases. -/
structure Rail (A : I → Base) (n : I → ℕ) where
  X (i : I) : (A i).R.Bundle
  s i : Stack (X i) (n i)

namespace Rail

variable (R T : Rail A n)

abbrev Y i := (R.s i).Y

abbrev Active (U : UFrame I) := UI U R.Y

abbrev Arrow := ∀ i, Mor (R.X i).obj (T.X i).obj

abbrev map (f : R.Arrow T) := fun i => (R.s i).map (T.s i) (f i)
abbrev dry (x : ∀ i, (R.X i).Cut) := fun i => (R.s i).dry (x i)
abbrev wet (p) (a b) (x : ∀ i, Win (R.X i) p a b) :=
  fun i => (R.s i).wet ((A i).prime p) a b (x i)

end Rail

/-- A panel if the rail has UI layers. (At negative widths the bridge and
limit need not be available; we still want the ambient data.) -/
structure Rack (r : Base.Relay U A B) (R : Rail A n) where
  Z : B.R.Bundle
  Raw : Type
  [lat : CompleteLattice Raw]
  [rank : Ranked Raw]
  [ok : CutOK Raw]
  span : RankSpan Raw Z.Cut
  q (h : R.Active U) : Bridge r.p R.Y Z
  lim (h : R.Active U) : RankLimit U (fun i => (R.Y i).Cut) 1 Raw
  surj h : Function.Surjective (lim h)
  cut h x y : (q h).Cut x y ↔ ∃ z, span.src z = lim h x ∧ span.dst z = y

namespace Rack

attribute [instance] lat rank ok

instance (r : Base.Relay U A B) (R : Rail A n) : Nonempty (Rack r R) := by
  by_cases h : R.Active U
  · let m : Panel (r.p.bridge h) := Classical.ofNonempty
    exact ⟨{
      Z := r.p.lim h
      Raw := m.Raw
      span := m.span
      q := fun _ => r.p.bridge h
      lim := fun _ => m.lim
      surj := fun _ => m.surj
      cut := fun _ => m.cut
    }⟩
  · let m : Panel r.p.zero := Classical.ofNonempty
    exact ⟨{
      Z := 0
      Raw := m.Raw
      span := m.span
      q := fun a => (h a).elim
      lim := fun a => (h a).elim
      surj := fun a => (h a).elim
      cut := fun a => (h a).elim
    }⟩

variable {R T : Rail A n} (m : Rack r R) (k : Rack r T)

@[instance_reducible]
def panel (h : R.Active U) : Panel (m.q h) where
  Raw := m.Raw
  span := m.span
  lim := m.lim h
  surj := m.surj h
  cut := m.cut h

open Classical in
def dry (x : ∀ i, (R.X i).Cut) : m.Raw :=
  if h : R.Active U then m.lim h (R.dry x) else ⊥

open Classical in
def wet (p) (a b) (x : ∀ i, Win (R.X i) p a b) : Win m.Z p a b :=
  if h : R.Active U then (r.prime p).win (m.q h) a b (R.wet p a b x) else ⊥

open Classical in
def push (f : R.Arrow T) : m.Raw → k.Raw :=
  if h : R.Active U ∧ T.Active U then (m.panel h.1).push (k.panel h.2) (R.map T f)
  else fun _ => ⊥

open Classical in
def lift (f : R.Arrow T) : Mor m.Z.obj k.Z.obj :=
  if h : R.Active U ∧ T.Active U then (m.q h.1).mor (k.q h.2) (R.map T f) else 0

abbrev liftG (f : R.Arrow T) := m.Z.map k.Z (m.lift k f)

def Read (x : ∀ i, (R.X i).Cut) (y : m.Z.Cut) : Prop :=
  m.span.Visible (m.dry x) ∧ m.span.send (m.dry x) = y

variable (h : R.Active U) (l : T.Active U)

theorem dry_eq (x) : m.dry x = m.lim h (R.dry x) := by rw [dry, dite_eq_left h]

theorem wet_eq (p a b x) :
    m.wet p a b x = (r.prime p).win (m.q h) a b (R.wet p a b x) := by rw [wet, dite_eq_left h]

theorem push_eq (f) : m.push k f = (m.panel h).push (k.panel l) (R.map T f) := by
  rw [push, dite_eq_left (And.intro h l)]

theorem lift_eq (f) : m.lift k f = (m.q h).mor (k.q l) (R.map T f) := by
  rw [lift, dite_eq_left (And.intro h l)]

theorem read_iff (x y) : m.Read x y ↔ (m.q h).Cut (R.dry x) y := by
  rw [Read, m.dry_eq h]
  exact ((m.panel h).cut_iff ..).symm

end Rack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
