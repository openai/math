module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.BinaryOperations

/-!
# Three volumes and simple pivots

Formulas in *p-adic Schanuel*. Credits as in Pair etc., compare also
PadicSchanuel.LatticeGeometry.PresentationEstimates (two packed volumes instead).

First, two operands just gates times a generator. We can recognize
the call in the empirical switch volumes by `Price.opening`.
And `Fixed.cancel` gives an *exact* cancellation and row change,
working also before the limit. Pivot construction gives valid
independent rows even with arbitrary substitutions in the second
column block. Applies in particular for any product of identity
wires (volume zero by GeneratorGeometry).

Second, arbitrary raw presentations. We read the call by **three**
empirical volumes in exactly the form in the text, as an ultrafilter
identity in Ht.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Matrix Filter Topology

def swapTag {l r : PortLayout} (a : PairTag l r) : PairTag r l :=
  ⟨a.portLayout,a.inR,a.inL,a.locR,a.locL,a.injR,a.injL,fun _ _ => (a.ne _ _).symm⟩

section

variable {X : Type} [Fintype X]

/-- The pivot: see `Fixed.matrix`. -/
abbrev pivot (g : Gen X) (a : PairTag g.portLayout g.portLayout) (W : Matrix X X ℂ) : Gen X :=
  dial g g W (swapTag a)

abbrev pay [DecidableEq X] (g : Gen X) (c : ℂ) (hc : c ≠ 0) : Gen X :=
  g.push _ (.csmul_one hc)

variable (o : Wheel)

def stacked (p : Tablet X) (a : p.clay.Ink) := o.total (p.pack a).gen

-- Equation-only total.
def equations (p : Tablet X) (a : p.clay.Ink) := o.total (p.pack a).cond

end

structure Fixed (o : Wheel) (X : Type) [Fintype X] [DecidableEq X] : Prop where
  matrix (g : Gen X) (a) (W) :
    (pivot g a W).mat = g.mat * probe a.inL + W * g.mat * probe a.inR
  cancel (g : Gen X) (a : PairTag g.portLayout g.portLayout)
    (U : Matrix X X ℂ) (h : Surj U) (V : Matrix X X ℂ) (k : Surj V) (c : ℂ) (hc : c ≠ 0) :
    let W := c • (U⁻¹ * V)
    let r := opening (g.push U h) (pay (g.push V k) c hc) a
    (pivot g a W).mat = U⁻¹ * r.mat ∧ g.mat = U⁻¹ * (g.push U h).mat ∧
    o.vol r - o.vol (g.push U h) = o.vol (pivot g a W) - o.vol g
  blocks (p q : Tablet X) (v : (p.join q).clay.Var → ℂ) :
    (p.join q).output *ᵥ v =
      p.output *ᵥ (v ∘ p.left q) + q.output *ᵥ (v ∘ p.right q) ∧
    ((p.join q).r *ᵥ v) ∘ (Sigma.mk false) = p.r *ᵥ (v ∘ p.left q) ∧
    ((p.join q).r *ᵥ v) ∘ (Sigma.mk true) = q.r *ᵥ (v ∘ p.right q)
  gate (p : Tablet X) (a) (U h) :
    equations o (p.push U h) a = equations o p a ∧
    stacked o (p.push U h) a = stacked o p a + o.t * Real.log (o.v U.det)

variable {ι : Type} [Hot] (C : PriceSystem ι) (R : Reg ι)

def Radius {cc : ι → Clay} (a : ∀ i, (cc i).Ink) :=
  Cap C.U (fun i => (a i).portLayout.rad / C.eps i)

structure Three {p q} (t : Tray C.mood R.bulk R p) (u : Tray C.mood R.bulk R q)
    (a : ∀ i, (p i).clay.Ink) (b : ∀ i, (q i).clay.Ink)
    (w : ∀ i, ((p i).join (q i)).clay.Ink) : Prop where
  eq : Tendsto (fun i => (equations (C.wheel i) ((p i).join (q i)) (w i)
    - equations (C.wheel i) (p i) (a i) - equations (C.wheel i) (q i) (b i))
    / R.bulk i) C.U (𝓝 0)
  value (s : ℝ) (y : AmbientLattice C R.bulk R) (h : u.lat C = shift y (-s)) :
    call (t.lat C) y s = trim C.U (fun i =>
      (stacked (C.wheel i) ((p i).join (q i)) (w i)
        - equations (C.wheel i) (q i) (b i)
        - stacked (C.wheel i) (p i) (a i)) / R.bulk i)

structure Price : Prop where
  push (X Y : Frame ι) (d : Bulk ι) (g : BoundedGenerator C.mood d X) (M h k) :
    (g.push Y M h k).scroll.lat C = (g.scroll.lat C).push Y M h
  opening (g h : BoundedGenerator C.mood R.bulk R)
    (a : g.Tags h) (ha : PairFits C.mood a)
    (s : ℝ) (c : ι → ℂ) (hc : ∀ i, c i ≠ 0) (k : ∀ i, c i ∈ C.K)
    (hs : Tendsto (fun i => C.t i * Real.log (C.v (c i))) C.U (𝓝 (-s))) :
    call (g.scroll.lat C) (h.scroll.lat C) s =
      trim C.U (fun i =>
        (C.wheel i).vol (opening (g.gen i) (pay (h.gen i) (c i) (hc i)) (a i))
        - (C.wheel i).vol (g.gen i))
  three {p q} (t : Tray C.mood R.bulk R p) (u : Tray C.mood R.bulk R q)
    (a b w) (ha : Radius C a) (hb : Radius C b) (hw : Radius C w) :
    Three C R t u a b w

structure Laws : Prop where
  fixed (o X) [Fintype X] [DecidableEq X] : Fixed o X
  hot : Hot
  price [Hot] (ι : Type) (C : PriceSystem ι) (R : Reg ι) : Price C R

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Strike
