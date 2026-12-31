module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Deficit
public import OAI.NumberTheory.Langlands.LatticeModifications.Value

/-!
# Full polynomial meter readings
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Ordnance Lab Collapse _root_.Filter
open scoped NNRat

variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {q : Counter S σ}

namespace Ordnance

/-- Polynomial response on a single tested object. -/
structure Paper (q : Counter S σ) where
  χ : q.desk.Poly
  read : q.desk.Script → q.desk.Poly
  blend {s t w z} : q.dir.Eligible s → q.dir.Eligible t → q.dir.Eligible w →
    q.desk.Blend s t z w → read s = read t + z • read w
  diff {s t a} : q.dir.Eligible s → q.dir.Eligible t →
    q.desk.Blend s t 1 (q.desk.whole a) →
    read s = read t + Euler.diff a χ

def Meter.write (χ : q.desk.Poly) (L : q.desk.Poly →ₗ[ℂ] ℂ) :
    q.desk.Poly →ₗ[ℂ] ℂ where
  toFun a := L (Euler.diff a χ)
  map_add' _ _ := by rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c _ := by rw [map_smul,LinearMap.smul_apply,map_smul]; rfl

def Meter.Plays (u : Meter q) (χ : q.desk.Poly) (L : q.desk.Poly →ₗ[ℂ] ℂ) :=
  u.Symbols (Meter.write χ L)


lemma Meter.Plays.no_loss {u : Meter q} {χ L} (p : u.Plays χ L)
    {m : Interval} {F} (h : F ∈ m.loss q)
    (zero : ∀ d, Euler.diff (q.desk.deriv (q.desk.v d)) χ = 0) : F u = 0 := by
  refine u.no_loss h p (fun a i => ?_)
  suffices Euler.diff a χ = 0 by change L _ = _; rw [this,map_zero]
  rw [Desk.vertical, Ideal.span] at i
  induction i using Submodule.span_induction with
  | mem _ he => obtain ⟨d,rfl⟩ := he; exact zero d
  | zero => simp
  | add _ _ _ _ i j => simp [i,j]
  | smul c y _ i => change Euler.diff (c*y) _ = _; rw [Euler.diff_mul,i,map_zero]

namespace Paper

variable (w : Paper q) (L : q.desk.Poly →ₗ[ℂ] ℂ)

def meter : Meter q where
  eval s := L (w.read s)
  blend i j k e := by rw [w.blend i j k e, map_add,map_smul]; rfl

lemma plays : (w.meter L).Plays w.χ L := by
  intro s t a i j e
  change L (w.read s) - L (w.read t) = _
  rw [w.diff i j e, map_add, add_sub_cancel_left]
  rfl

variable {T : Shape R} {B : Ordnance T} {τ : Type} [Finite τ]
    {u : B.Offer τ} {P : B.D.Batch} {s : Finset ℤ} {k : ℤ}
    {f : Chord B τ A σ} {b : A.ChartBook σ} {Y} {h : b.shelf.Active Y}


lemma plate (p : Paper (b.q Y)) (l) (t : u.Serve P s k f b h) (c) :
    Offer.plate t c (p.meter l).eval = l (Offer.plate t c p.read) := by
  simp only [Offer.plate,map_sum,map_smul]
  rfl

end Paper

variable {R' : Register q.dir} {dim : ℕ} {T : Tariff}

def registerPaper (v : R'.Valid dim T) (X : R'.home.C.Obj) : Paper q where
  χ := R'.home.P.χ X
  read s := R'.read s X
  blend i j k e := v.laws.blend i.sound j.sound k.sound (v.reads i.sound)
    (v.reads j.sound) (v.reads k.sound) e X (v.top X)
  diff i j e := by
    rw [v.laws.blend i.sound j.sound (q.desk.sound_whole _) (v.reads i.sound)
      (v.reads j.sound) (v.laws.whole _) e X (v.top X),one_smul]

variable [Module ℚ≥0 q.dir.desk.E] {t : Till q.dir} [TillLaw]

def parchment (h : t.Equipped dim) (X : t.home.C.Obj) : Paper q :=
  registerPaper (TillLaw.valid h).register X

variable [RateTheorem]

def FloorPrice (q : Counter S σ) (z : q.desk.ι → ℂ) (a : ℝ) :=
  q.dir.cone.Le (a • q.dir.old.vec 1) (im z)

def rateCap (tag : RateTag) (n dim : ℕ) (r m a : ℝ) :=
  rate dim (tag.j+n) tag.c tag.dep m / (a*r)^(tag.j+n)


/-- Range of allowed further derivatives and evaluation translates.
`r` a radius multiplier fixed by the measurement; `a` a scale,
`m` an aspect constant.
-/
structure PriceBox (q : Counter S σ) (z x : q.desk.ι → ℂ) (l : List (q.desk.ι → ℝ))
    (r m a : ℝ) : Prop where
  ok : z ∈ q.dir.cone.ctube
  unit : 0 < a
  lower : FloorPrice q z a
  aspect : 0 ≤ m
  point : q.dir.cone.FitsC (x + z) (m • im z)
  asks : ∀ y ∈ l, q.dir.cone.Fits ((a*r) • y) (im z)

lemma cap_parchment (h : t.Equipped dim) (X : t.home.C.Obj)
    {z x l r m a} (p : PriceBox q z x l r m a) (tag) :
    ((parchment h X).meter (runeAt x l)).Cap tag r
      (rateCap tag l.length dim r m a * (t.home.P.fare z X).m) := by
  intro _ hc
  exact h.value_le p.ok p.aspect p.point ((hc.smul p.unit).mono p.lower) l p.asks X

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
