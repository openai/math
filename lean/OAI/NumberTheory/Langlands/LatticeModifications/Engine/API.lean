module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Reel.Allows
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Stock

/-!
# Engine

ABI for converting finite-width job schedules to rehearseable pricing.
No waveform or echo theory needed at this layer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine

open Rates Real

variable {Leg : Type} {c : ClockData Leg}

structure Dock (c : ClockData Leg) (α : Type) where
  summand : c.Summand
  tag : α
  variant : c.Variant

structure Job (c : ClockData Leg) (α : Type) where
  pair : Bool
  run : Bool
  summand : c.Summand
  tag : Lane pair → α
  variant : Lane pair → c.Variant
  width : ℝ

structure Orders (c : ClockData Leg) (α J C : Type) where
  job : J → Job c α
  focus : C → J

variable {α J C : Type} {p : Nat.Primes} {h : Chassis c}
  {m : Micro} {w : Stock m} {b : ℕ}

/-- Library of trajectories at a site. -/
abbrev Library (α : Type) (h : Chassis c) (p : Nat.Primes) :=
  ∀ d : Dock c α, Traj p (h.Ax d.summand)

open Classical in
def capacity [Fintype Leg] (c : ClockData Leg) (tag : w.Leaf → α) (a : α) : ℝ :=
  ∑ l, if tag l = a then c.variantWidth (w.chip l) m (w.worker l) else 0

namespace Job

variable (e : Job c α)

def dock (l : Lane e.pair) : Dock c α :=
  ⟨e.summand, e.tag l, e.variant l⟩

def view (X : Library α h p) : Lane e.pair → Traj p (h.Ax e.summand) :=
  fun l => X (e.dock l)

abbrev Changes (h : Chassis c) (b : ℕ) := Control b e.pair (h.Ax e.summand)

open Classical in
def debit (b : ℕ) (q : ℝ) (d : Dock c α) : ℝ :=
  ∑ l, if e.dock l = d then e.width * load b q e.pair e.run else 0

end Job

namespace Orders

structure Valid [Fintype Leg] [Fintype J] [Fintype C]
    (o : Orders c α J C) (b : ℕ) (q B : ℝ) (tag : w.Leaf → α) : Prop where
  nonneg (j) : 0 ≤ (o.job j).width
  sum : ∑ j, (o.job j).width ≤ B
  capacity (d : Dock c α) :
    (1+B⁻¹) * (∑ j, (o.job j).debit b q d) ≤ capacity c tag d.tag
  count : Fintype.card C ≤ B
  focus (i) : (o.job (o.focus i)).pair = false ∧
    (o.job (o.focus i)).run = true ∧ B⁻¹ ≤ (o.job (o.focus i)).width

abbrev Command (o : Orders c α J C) (h : Chassis c) (b : ℕ) :=
  ∀ j, (o.job j).Changes h b

namespace Command

variable {o : Orders c α J C} (v : o.Command h b)

def Proper (p : Nat.Primes) (K B s u : ℝ) : Prop :=
  ∀ j, (v j).Plausible p K B s u (o.job j).run

abbrev Reports := ∀ j, (v j).Records

def total [Fintype J] (q t : ℝ) (r : v.Reports) : ℝ :=
  ∑ j, (o.job j).width * (v j).wage q (o.job j).run t (r j)

def Safe (R s u : ℝ) (X : Library α h p) : Prop :=
  ∀ j, (v j).Safe R s u ((o.job j).view X)

def Good (D : ℕ) (K R : ℝ) (X : Library α h p) (t : ℝ) (r : v.Reports) : Prop :=
  ∀ j, (v j).Quote D K R (o.job j).run ((o.job j).view X) t (r j)

def Exact (r : v.Reports) : Prop :=
  ∀ j, (v j).Exact (o.job j).run (r j)

/-- Wage test at a site. -/
structure Test [Fintype J] (D : ℕ) (K R B u H : ℝ) (X : Library α h p)
    (lo hi : ℝ) : Prop where
  low : lo ≤ 0 ∨ ∃ t r, t ∈ Set.Icc 1 B ∧
    v.Good D K R X t r ∧ lo ≤ v.total (zoom p D) t r - u/B
  high : H ≤ hi ∨ ∃ r, v.Good D K R X 1 r ∧ v.Exact r ∧
    v.total (zoom p D) 1 r + u/B ≤ hi

end Command
end Orders

/-- Layout. `C` on nose for colors. -/
structure Rig (c : ClockData Leg) (w : Stock m) (C : Type) where
  R : Reel c
  hire : Hire w R
  level : R.Levels
  group : R.Slot → Option C

namespace Rig

variable (r : Rig c w C)

def dock (tag : w.Leaf → α) (j : r.R.Slot) : Dock c α :=
  ⟨r.R.summand j.1, tag (r.hire.leaf j), r.hire.variant j⟩

def film (tag : w.Leaf → α) (X : Library α h p) : r.R.Film h p :=
  fun j => (X (r.dock tag j)).shift (r.hire.recut j).val

variable [Fintype C] [DecidableEq C]

def g : r.R.Groups where
  Color := C
  group := r.group

def mass (i : C) : ℝ := r.g.mass m (some i)

def tipMass (i : C) : ℝ :=
  ∑ j : r.g.Part (some i), if r.level j.val = 0 then r.R.wt m j.val.1 else 0

structure Layout [Fintype Leg] (tag : w.Leaf → α) (o : Orders c α J C)
    (b : ℕ) (q R s : ℝ) : Prop where
  fit : r.R.Fit m s r.level r.g
  hire : r.hire.Fits
  range (j) : (r.hire.recut j).val ≤ R
  color (j i) (h : r.group j = some i) :
    r.dock tag j = (o.job (o.focus i)).dock (left _) ∧
    (r.hire.recut j).val ≤ 1 + log q ∧ r.level j ≤ 1
  other (j) (h : r.group j = none) : 2 ≤ r.level j
  mass (i) : (o.job (o.focus i)).width / (100 * Fintype.card C) ≤ r.mass i
  fraction (i) : r.mass i ≤ (2*b+1:ℝ) * r.tipMass i

end Rig

/-- Pre-repulsion at a specified film and loss. Uses a worst-case log label count. -/
def Stops {R : Reel c} {g : R.Groups} (m : Micro) (s u H : ℝ)
    (P : R.Plan g) (F : R.Swatches h) (T : R.Film h p) (i : g.Color) (w : ℝ) : Prop :=
  ∃ x : R.Paint h p, x.Valid s (depth s u) T ∧ x.Ready s P.early F.early ∧
  ∃ a D : ℝ, 0 < a ∧ a ≤ cap s ^ 3 ∧ 0 < D ∧ D ≤ cap s ^ 3 * u ∧
    let z : R.Temp := a • (fun j => if g.group j = some i then (P.coat i).t j else 0)
    let sq := ∑ j, R.wt m j.1 * ((z j)^2 * s ^ (1.5:ℝ))
    a * ((P.coat i).ell + u / cap s) + u / cap s + 2 * H +
      D * (w + (cap s)⁻¹) + sq / (2*D) ≤ x.bill m P.early z

namespace Rig

variable [Fintype J] [Fintype C] [DecidableEq C]
variable (r : Rig c w C) (p : Nat.Primes)

/-- Plan succeeds at all sites. -/
structure Delivers (D : ℕ) (K R B s u : ℝ) (tag : w.Leaf → α)
    {o : Orders c α J C} (v : o.Command h b)
    (P : r.R.Plan r.g) (F : r.R.Swatches h) : Prop where
  fits : P.Fits r.level s u
  reasonable (X : Library α h p) (hx : v.Safe R s u X) :
    ∀ j, (r.film tag X j).Sane ∧ (r.film tag X j).Bounded (body s)
  allows (X : Library α h p) (hx : v.Safe R s u X) (H lo hi : ℝ)
    (test : v.Test D K R B u H X lo hi) :
    P.Allows m s u H F (r.film tag X) lo hi
  stops (X : Library α h p) (hx : v.Safe R s u X) (i : C) (ρ)
    (tip : (v (o.focus i)).Tip D K s ((o.job (o.focus i)).view X) ρ)
    (H w : ℝ) (hH : H ≤ cap s * u) (hw : w ≤ r.mass i * s ^ (-1.8:ℝ)) :
    Stops m s u H P F (r.film tag X) i w

end Rig

/-- Engine theorem at given parameters and microscope. -/
def Service [Fintype Leg] (h : Chassis c) (p : Nat.Primes)
    (b D : ℕ) (K R B s : ℝ) (m : Micro) : Prop :=
  ∀ {α J C : Type} [Fintype J] [Fintype C] [DecidableEq C]
    (w : Stock m) (tag : w.Leaf → α) (o : Orders c α J C),
  o.Valid b (zoom p D) B tag →
    ∃ r : Rig c w C, r.Layout tag o b (zoom p D) R s ∧
      ∀ u > 0, ∀ v : o.Command h b, v.Proper p K B s u →
        ∃ P F, r.Delivers p D K R B s u tag v P F

open Filter

/-- Engine theorem. -/
def API : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} (h : Chassis c) (p : Nat.Primes)
    (b D : ℕ), 10 * (2*b+1:ℝ) ≤ √(zoom p D) →
  ∀ K ≥ 1, ∀ e : ℝ, 1 ≤ e →
    ∃ A ≥ 1, ∀ᶠ s : ℝ in atTop, ∀ᶠ m in comap Micro.M atTop,
      Service h p b D K (A * log s) (s ^ e) s m

end OAI.NumberTheory.Langlands.LatticeModifications.Engine
