module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Seawater
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.License
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Diviner

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open Topology.Langlands

open AG Space Wall Brackish _root_.CategoryTheory

@[expose] public noncomputable section

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

/-- Selected pixel, proper over layer. -/
structure Coast (D : Setting R) (O : Layer S) (σ : Type) (d : ℕ) where
  r : Reading D O
  Y : Deck O σ
  s : Y.special.gd.Pixel
  valid : Y.Valid
  proper : PQPProper (s.inc ≫ Y.special.map)
  dim : d = Nat.card S.Rung + Nat.card σ

/-- Literal pullback up through a refinement of layer. -/
structure Floe {O' : Layer S} (C' : Coast D O' σ d) (C : Coast D O σ d) where
  p : O'.Map O
  reads : p.Reads C'.r C.r
  g : C'.Y.space ⟶ C.Y.space
  vec : g ≫ C.Y.vec = C'.Y.vec
  total : IsPullback C'.Y.map g p.map C.Y.map
  k : C'.Y.special.space ⟶ C.Y.special.space
  comm : k ≫ C.Y.spIncl = C'.Y.spIncl ≫ g
  sp : IsPullback C'.Y.special.map k p.sp C.Y.special.map
  a : C'.s.space ⟶ C.s.space
  pixel : IsPullback C'.s.inc a k C.s.inc
  lift : C'.s.gd.Map C.s.gd a

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]

/-- Scoped intersection package. The trace is meant to extend the measure
on events of finite measure. -/
structure Scoop (C : Coast D O σ d) (ω : Brine D) (ν : D.Trace) where
  port : O.spAct.gd.Pixel
  mild : Mild ω C.r port.set
  μ : Cup.Degree port.gd (S.overhead O.level)
  rules : Scoped C.r port ν μ
  f : C.s.space ⟶ port.space
  image : f ≫ port.inc = C.s.inc ≫ C.Y.special.map
  stage : Cup.Stage port.gd C.s.gd f
  dim : DimLE C.s.space (S.overhead O.level + d)
  z : ECy C.s.space (S.overhead O.level + d)
  wet : C.Y.Wet C.s z

def Scoop.area {C : Coast D O σ d} {ω ν} (t : Scoop C ω ν)
    (ls : List C.s.gd.lineR) : ℝ :=
  t.μ.cup.app C.s.gd t.f ls t.z

open MeasureTheory GD.Pixel

/-- Marked origin of an effective-point piece.
A single orbit, so one may pick the point and marking arbitrarily. -/
structure Island (r : Reading D O) {Y : Special O} (p : Y.gd.Pixel) : Prop where
  unit : Fid.Calibration S (p.inc ≫ Y.base)
  fixed z u v : S.wingNumber (p.inc ≫ Y.base) z u = S.wingNumber (p.inc ≫ Y.base) z v
  vol (x : RootPt Y R.home) : IsCO x.stabilizer ∧ 0 < R.Haar.real x.stabilizer
  orbit (x y : RootPt Y R.home) :
    point x.pt ⊥ ∈ p.set → point y.pt ⊥ ∈ p.set →
    R.Haar.real x.stabilizer = R.Haar.real y.stabilizer ∧
      ∃ (j : R.JAll), ∃ a h, j • x = y.act a h ∧
        y.event r = (MulOpposite.op j • ·) ⁻¹' x.event r
  exists_point : ∃ (x : RootPt Y R.home), ∃ v, p.inc.app v = x.pt

structure Readable {C : Coast D O σ d} {ω ν} (t : Scoop C ω ν) : Prop where
  /-- Cutting and projection rules (within port as usual). -/
  laws : Cup.Laws t.μ t.μ.cup
  /-- Can apply them to pixels within our selection. -/
  stage {p} (h : p ≤ C.s) : Cup.Stage t.port.gd p.gd (narrow h ≫ t.f)
  /-- End rule: single marked point contribution. -/
  finish {p} (h : p ≤ C.s) (hd : DimLE p.space (S.overhead O.level))
    (hi : IrreducibleSpace p.space.Pt) :
    Island C.r p ∧
      ∀ (x : RootPt C.Y.special R.home) (v), p.inc.app v = x.pt →
      ∀ z, t.μ.cup.app p.gd (narrow h ≫ t.f) [] z =
        (ω.val (x.event C.r)).toReal / R.Haar.real x.stabilizer *
          S.wingNumber (p.inc ≫ C.Y.special.base) z v

/-- A single trace works simultaneously for all mild coasts with this shape,
their degrees begetting intersection products over every such coast.

Compute the degree also by the actual marked-point counts on the actual cutting
system. Refine layer, compare different cutting systems, etc.

Outside the mild range: the total must be infinite (selected components,
satellite centered, marked points can follow cuts). -/
structure Waves (S : Shape R) (ω : Brine D) (ν : D.Trace) : Prop where
  trace : Extends ω ν
  scoops {O : Layer S} [NeZero O.level] {σ : Type} [Finite σ] {d}
    (C : Coast D O σ d) : MildOn C.r ω C.s ↔ Nonempty (Scoop C ω ν)
  readable {O : Layer S} [NeZero O.level] {σ : Type} [Finite σ] {d} {C : Coast D O σ d}
    (t : Scoop C ω ν) : Readable t
  ledger {O : Layer S} [NeZero O.level] {σ : Type} [Finite σ] {d} {C : Coast D O σ d}
    (t : Scoop C ω ν) {H : Hasse C.s d} (k : Ledger H C.r) :
    k.total ω ≠ ⊤ ∧ H.line ∈ Cup.port _ ∧
      (k.total ω).toReal = t.area (List.replicate d H.line)
  rise {O O' : Layer S} [NeZero O.level] [NeZero O'.level] {σ : Type} [Finite σ] {d}
    {C : Coast D O σ d} {C' : Coast D O' σ d} (u : Floe C' C) :
    (MildOn C.r ω C.s ↔ MildOn C'.r ω C'.s) ∧
    ∀ (t : Scoop C ω ν) (t' : Scoop C' ω ν)
      (ls : List C.s.gd.lineR), ls.length = d → (∀ l ∈ ls, l ∈ Cup.port _) →
      t.area ls = t'.area (ls.map (GD.linePull u.lift))
  detect {O : Layer S} [NeZero O.level] {σ : Type} [Finite σ] {d} (C : Coast D O σ d)
    (sel : C.Y.Selects C.s) (still : StillCenter C.s)
    {H : Hasse C.s d} (pat : Patency C.r H) (k : Ledger H C.r) :
    k.total ω ≠ ⊤ → MildOn C.r ω C.s

end
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
