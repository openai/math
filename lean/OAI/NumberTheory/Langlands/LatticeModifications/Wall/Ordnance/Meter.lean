module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Scaffold

public import Mathlib.Order.Filter.Germ.Basic

/-!
# Meter readings on individual rigs

To work with finite measurements, we consider a single testing rig
at a time and any additive reading of eligible scripts. An identity
holding for every sufficiently refined rig and every meter is a
germ identity. This lets us work algebraically on measurements,
while identifying them on sufficiently refined rigs via recipes.

For instance polynomial identities on an actual testing rig can
be checked by using **all** evaluation meters of full polynomials.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

open AG Lab Filter Plaques

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]


/-- Reading on a single rig. -/
structure Meter (q : Counter S σ) where
  eval : q.desk.Script → ℂ
  blend {s t w z} :
    q.dir.Eligible s → q.dir.Eligible t → q.dir.Eligible w →
    q.desk.Blend s t z w → eval s = eval t + z * eval w

variable {q : Counter S σ}

lemma Meter.agree (u : Meter q) {s t} (i : q.dir.Eligible s) (j : q.dir.Eligible t)
    (a : q.desk.Agree s t) : u.eval s = u.eval t := by
  simpa using u.blend i j j (a.blend _)

/-- A budget over horizontal unit widths. -/
def Meter.Cap (u : Meter q) (t : RateTag) (r C : ℝ) :=
  ∀ s, q.dir.Cheap s t r (q.dir.old.vec 1) → ‖u.eval s‖ ≤ C

namespace ChartBook

structure Spot (b : A.ChartBook σ) where
  rig : A.Rig
  active : b.shelf.Active rig
  meter : Meter (b.q rig)

def season (b : A.ChartBook σ) : Filter b.Spot := comap Spot.rig atTop

abbrev Prices (b : A.ChartBook σ) := Germ b.season ℂ

variable {b : A.ChartBook σ}

lemma high : Tendsto Spot.rig b.season atTop :=
  tendsto_comap

lemma in_season (p : b.Spot → Prop) :
    (∀ᶠ s in b.season, p s) ↔ ∀ᶠ X : A.Rig in atTop, ∀ h m, p ⟨X,h,m⟩ := by
  constructor
  · rintro ⟨g,a,t⟩
    exact (eventually_mem_set.mpr a).mono fun _ g h m => t (a := ⟨_,h,m⟩) g
  · intro e
    exact (high.eventually e).mono fun s i => i s.active s.meter

end ChartBook

variable {b : A.ChartBook σ}

namespace Leaf

open Classical in
def report (l : A.Leaf σ) (s : b.Spot) :=
  if h : Nonempty (l.Home b s.active) then s.meter.eval h.some.load else 0

def ask (l : A.Leaf σ) (b : A.ChartBook σ) : b.Prices :=
  (l.report : b.Spot → ℂ)

variable {l k w : A.Leaf σ}

lemma report_eq (u : l.book.Unique) (s : b.Spot) (i : l.Home b s.active) :
    l.report s = s.meter.eval i.load := by
  have h := Nonempty.intro i
  rw [report,dite_eq_left h,Dock.pinned trivial u h.some i]

lemma Same.ask (e : Same b l k) (g : b.Scaffold)
    (u : l.book.Unique) (v : k.book.Unique) : l.ask b = k.ask b := by
  apply Germ.coe_eq.mpr
  filter_upwards [ChartBook.high.eventually (e.runs g)] with s es
  obtain ⟨i,j,a⟩ := es s.active
  rw [report_eq u s i,report_eq v s j]
  exact s.meter.agree i.eligible j.eligible a

lemma Mix.ask {c} (e : Mix b l k c w) (g : b.Scaffold)
    (u : l.book.Unique) (v : k.book.Unique) (y : w.book.Unique) :
    l.ask b = k.ask b + c • w.ask b := by
  change l.ask b = ((fun s : b.Spot => k.report s + c * w.report s) : b.Prices)
  apply Germ.coe_eq.mpr
  filter_upwards [ChartBook.high.eventually (e.runs g)] with s es
  obtain ⟨i,j,p,a⟩ := es s.active
  rw [report_eq u s i,report_eq v s j,report_eq y s p]
  exact s.meter.blend i.eligible j.eligible p.eligible a

lemma report_le (u : l.book.Unique) {t r}
    (cheap : l.val.q.dir.Cheap l.script t r (l.val.q.dir.old.vec 1))
    {C} (s : b.Spot) (i : l.Home b s.active) (h : s.meter.Cap t r C) :
    ‖l.report s‖ ≤ C := by
  rw [report_eq u s i]
  apply h
  have e := cheap.pass_old i.leg.pass
  have y : rx (Chord.refl A σ).width 1 = 1 := Counter.Map.wd_id (P := l.val.q) 1
  simp [y] at e
  exact e

end Leaf
end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
