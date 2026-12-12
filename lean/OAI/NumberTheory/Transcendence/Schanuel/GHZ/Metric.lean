module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Models
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellAction
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellInstances

/-!
# Templates: geometry specification

Interface of the CAT and metric-geometry step (cold geometry based
on straightness; warming preserving the metric templates).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ShiftedLattice Figure

variable {ι : Type} {s : Season ι}

section
variable [Sound] [Frames] [HasCellAction]

/-- Basic laws of the arithmetic figures in a model. -/
class Basic (m : Model s) : Prop where
  vol_pt {X : ThermalReg s.thermalScale} (p : Figure s X) : vol (p.pt m) = 0

  call_prod_right {X Y : ThermalReg s.thermalScale} (p p' : Figure s X) (q : Figure s Y) :
    call ((p.prod q).pt m) ((p'.prod q).pt m) = call (p.pt m) (p'.pt m)

  call_prod_left {X Y : ThermalReg s.thermalScale} (p : Figure s X) (q q' : Figure s Y) :
    call ((p.prod q).pt m) ((p.prod q').pt m) = call (q.pt m) (q'.pt m)

  call_relabel {X Y : ThermalReg s.thermalScale} (p q : Figure s X) (e : ∀ i, X i ≃ Y i) :
    call ((p.relabel e).pt m) ((q.relabel e).pt m) = call (p.pt m) (q.pt m)

  call_wing {X : ThermalReg s.thermalScale} (p q : Figure s X) (c : ∀ i, Config (X i)) :
    call ((p.wing c).pt m) ((q.wing c).pt m) = call (p.pt m) (q.pt m)

  pt_relabel_refl {X : ThermalReg s.thermalScale} (p : Figure s X) :
    (p.relabel (Y := X) (fun _ => .refl _)).pt m = p.pt m

  pt_relabel_trans {X Y Z : ThermalReg s.thermalScale} (p : Figure s X)
    (e : ∀ i, X i ≃ Y i) (f : ∀ i, Y i ≃ Z i) :
    ((p.relabel e).relabel f).pt m = (p.relabel (fun i => (e i).trans (f i))).pt m

  pt_relabel_prod {X X' Y Y' : ThermalReg s.thermalScale} (p : Figure s X) (q : Figure s Y)
    (e : ∀ i, X i ≃ X' i) (f : ∀ i, Y i ≃ Y' i) :
    ((p.prod q).relabel (fun i => (e i).prodCongr (f i))).pt m =
      ((p.relabel e).prod (q.relabel f)).pt m

  pt_swap {X Y : ThermalReg s.thermalScale} (p : Figure s X) (q : Figure s Y) :
    ((p.prod q).relabel (fun _ => .prodComm ..)).pt m = (q.prod p).pt m

  pt_assoc {X Y Z : ThermalReg s.thermalScale} (p : Figure s X) (q : Figure s Y) (r : Figure s Z) :
    (((p.prod q).prod r).relabel (fun _ => .prodAssoc ..)).pt m = (p.prod (q.prod r)).pt m

  pt_unit_right {X : ThermalReg s.thermalScale} (p : Figure s X) :
    ((p.prod (Figure.wire ThermalReg.warm_unit 0)).relabel (fun _ => .prodPUnit ..)).pt m = p.pt m

  pt_signed_le {X : ThermalReg s.thermalScale} (hX : X.Warm) (c d : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) :
    (signed hX c a b).pt m = (signed hX d a b).pt m

  pt_wing_signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b : ℝ) :
    ((signed hX c a b).wing c).pt m = (signed hX c b a).pt m

  pt_relabel_signed {X Y : ThermalReg s.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))
    (e : ∀ i, X i ≃ Y i) {a b : ℝ} (h : a ≤ b) :
    ((signed hX c a b).relabel e).pt m = (signed hY d a b).pt m

  exists_signed_relabel {X Y : ThermalReg s.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i)) (h : ∀ i, (c i).n = (d i).n) :
    ∃ e, ∀ a b, ((signed hX c a b).relabel e).pt m = (signed hY d a b).pt m

  pt_prod_signed {X Y : ThermalReg s.thermalScale} (hX : X.Warm) (hY : Y.Warm)
    (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i)) (a b : ℝ) :
    ((signed hX c a b).prod (signed hY d a b)).pt m =
      (signed (hX.pair hY) (fun i => (c i).prod (d i)) a b).pt m

  pt_signed_diag {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i)) (a : ℝ) :
    (signed hX c a a).pt m = (Figure.wire hX a).pt m

  pt_signed_zero {X : ThermalReg s.thermalScale} (hX : X.Warm) (h : X.rate = 0)
    (c : ∀ i, Config (X i)) (a b : ℝ) :
    (signed hX c a b).pt m = spaceO _ _

  call_signed_decay {X : ThermalReg s.thermalScale} (hX : X.Warm)
    (c : ∀ i, Config (X i)) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    call (spaceO _ _) ((signed hX c a b).pt m) t ≤
      let d := Real.sqrt (X.rate / 2 * (a^2 + b^2))
      2 * d * Real.exp (-t / d)

  pt_wire_zero {X : ThermalReg s.thermalScale} (hX : X.Warm) :
    (Figure.wire hX 0).pt m = spaceO _ _

  small_wire {X : ThermalReg s.thermalScale} (hX : X.Warm) (a : ℝ) :
    ((Figure.wire hX a).pt m).val.Small

  pt_cell_prod {X Y : ThermalReg s.thermalScale} {p : Figure s X} {q : Figure s Y}
    {x : Cell m.W (m.post X)} {y : Cell m.W (m.post Y)}
    (hx : p.pt m = x.point) (hy : q.pt m = y.point) :
    (p.prod q).pt m = (x ⊠ y).point

  pt_cell_relabel {X Y : ThermalReg s.thermalScale} {p : Figure s X} {x : Cell m.W (m.post X)}
    (hx : p.pt m = x.point) (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).pt m = (run (MatrixIso.perm (fun j => e (m.ix j)) : m.post X ⇝ m.post Y) x).point

  pt_cell_wing {X : ThermalReg s.thermalScale} {p : Figure s X} {x : Cell m.W (m.post X)}
    (hx : p.pt m = x.point) (c : ∀ i, Config (X i)) :
    (p.wing c).pt m = (run (GHZ.wing (m.post X) (fun j => c (m.ix j))) x).point

  pt_cell_prod_wing {X Y : ThermalReg s.thermalScale} {p : Figure s X} {q : Figure s Y}
    {x : Cell m.W (m.post (X ◇ Y))} (hx : (p.prod q).pt m = x.point)
    (c : ∀ i, Config (Y i)) :
    (p.prod (q.wing c)).pt m =
      (run ((idG : m.post X ⇝ m.post X) ⨷ GHZ.wing (m.post Y) (fun j => c (m.ix j))) x).point

section
variable {A B : Type*} [Lattice A] [Lattice B] [Book A] [Book B]
  [MetricSpace A] [MetricSpace B] [Priced A] [Priced B] {a a' : A} {b b' : B}

omit [Sound] [Frames] [HasCellAction] in
lemma dist_le_of_call (h : call a a' ≤ call b b') (h' : call a' a ≤ call b' b) :
    dist a a' ≤ dist b b' := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [Priced.dist_sq, Priced.dist_sq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact MeasureTheory.integral_mono
    ((integrable_call ..).integrable.add (integrable_call ..))
    ((integrable_call ..).integrable.add (integrable_call ..))
    (fun t => add_le_add (h t) (h' t))

omit [Sound] [Frames] [HasCellAction] in
lemma dist_eq_of_call (h : call a a' = call b b') (h' : call a' a = call b' b) :
    dist a a' = dist b b' :=
  le_antisymm (dist_le_of_call h.le h'.le) (dist_le_of_call h.ge h'.ge)
end

namespace Basic
variable {X Y : ThermalReg s.thermalScale} {m : Model s} [Basic m]

lemma dist_prod_right (p p' : Figure s X) (q : Figure s Y) :
    dist ((p.prod q).pt m) ((p'.prod q).pt m) = dist (p.pt m) (p'.pt m) :=
  dist_eq_of_call (call_prod_right ..) (call_prod_right ..)

lemma dist_prod_left (p : Figure s X) (q q' : Figure s Y) :
    dist ((p.prod q).pt m) ((p.prod q').pt m) = dist (q.pt m) (q'.pt m) :=
  dist_eq_of_call (call_prod_left ..) (call_prod_left ..)

lemma dist_relabel (p q : Figure s X) (e : ∀ i, X i ≃ Y i) :
    dist ((p.relabel e).pt m) ((q.relabel e).pt m) = dist (p.pt m) (q.pt m) :=
  dist_eq_of_call (call_relabel ..) (call_relabel ..)

lemma dist_wing (p q : Figure s X) (c : ∀ i, Config (X i)) :
    dist ((p.wing c).pt m) ((q.wing c).pt m) = dist (p.pt m) (q.pt m) :=
  dist_eq_of_call (call_wing ..) (call_wing ..)

lemma prod_congr {p p' : Figure s X} {q q' : Figure s Y}
    (ha : p.pt m = p'.pt m) (hb : q.pt m = q'.pt m) :
    (p.prod q).pt m = (p'.prod q').pt m := by
  trans (p'.prod q).pt m
  · rw [← dist_eq_zero, dist_prod_right, ha, dist_self]
  · rw [← dist_eq_zero, dist_prod_left, hb, dist_self]

lemma relabel_congr {p q : Figure s X} (h : p.pt m = q.pt m) (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).pt m = (q.relabel e).pt m := by
  rw [← dist_eq_zero, dist_relabel, h, dist_self]

end Basic
end

open scoped unitInterval

/-- Chord notation on real coordinates. -/
def ray (x y : ℝ) (p : I) := (1-(p:ℝ)) * x + p * y

section
variable [Sound] [Frames]

/-- Two-register chart (for a ≤ b). -/
def Figure.chart {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b u v : ℝ) : Figure s (X ◇ X) :=
  if u ≤ v then west hX c a b u v else east hX c a b u v

variable (m : Model s)

/-- Distance comparison for all figures. -/
def DistanceContracts (n : Model s) : Prop :=
  ∀ {X} (p q : Figure s X), dist (p.pt n) (q.pt n) ≤ dist (p.pt m) (q.pt m)

def WireMetric : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (a b : ℝ),
    dist ((Figure.wire hX a).pt m) ((Figure.wire hX b).pt m) ^ 2 =
      X.rate * (a - b) ^ 2

def Axial : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b b' : ℝ),
    dist ((signed hX c a b).pt m) ((signed hX c a b').pt m) ^ 2 =
      X.rate / 2 * (b - b') ^ 2

/-- A control instance. -/
def Control : Prop :=
  ∀ {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (e : ∀ i, (X i × X i) ≃ (X i × X i)),
    (∀ i p, (e i p).2 = p.2) →
    ((west hX c 0 0 0 1).relabel e).pt m = (west hX c 0 0 0 1).pt m

structure Tie : Prop where
  tie {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) (u : ℝ) :
    (west hX c a b u u).pt m = (east hX c a b u u).pt m

/-- Lines in charts give chords. -/
structure Straight : Prop extends Tie m where
  chord_signed {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b a' b' : ℝ) (p : I) :
    CAT.chord ((signed hX c a b).pt m) ((signed hX c a' b').pt m) p =
      (signed hX c (ray a a' p) (ray b b' p)).pt m

  chord_chart {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') (u v u' v' : ℝ) (p : I) :
    CAT.chord ((chart hX c a b u v).pt m) ((chart hX c a' b' u' v').pt m) p =
      (chart hX c (ray a a' p) (ray b b' p) (ray u u' p) (ray v v' p)).pt m

/-- Single plane metric. -/
structure Surface : Prop where
  dist_signed_sq {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b a' b' : ℝ) :
    dist ((signed hX c a b).pt m) ((signed hX c a' b').pt m) ^ 2 =
      X.rate / 2 * ((a - a') ^ 2 + (b - b') ^ 2)

variable [HasCellAction]

/-- Membership and centering, in this model. -/
def Core {X : ThermalReg s.thermalScale} (p : Figure s X) : Prop :=
  ∃ x : Cell m.W (m.post X), p.pt m = x.point ∧ Balanced (cellO _ _) x

/-- The template metric conclusions. -/
structure Ridge : Prop extends Straight m, Surface m where
  dist_chart_sq {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') (u v u' v' : ℝ) :
    dist ((chart hX c a b u v).pt m) ((chart hX c a' b' u' v').pt m) ^ 2 =
      X.rate / 2 * ((a - a') ^ 2 + (b - b') ^ 2 + (u - u') ^ 2 + (v - v') ^ 2)

  signed_core {X : ThermalReg s.thermalScale} (hX : X.Warm) (c : ∀ i, Config (X i))
    (a b : ℝ) : Core m (signed hX c a b)

end

/-- Cold geometry and its warming step. -/
class MetricLaw : Prop where
  cold [Sound] [Frames] [HasCellAction]
    {ι : Type} {s : Season ι} {m : Model s} [Basic m] :
    Straight m → WireMetric m → Ridge m

  warm [Sound] [Frames] [HasCellAction]
    {ι : Type} {s : Season ι} {m n : Model s} [Basic m] [Basic n] :
    Ridge m → DistanceContracts m n → Axial n → Control n → Ridge n
