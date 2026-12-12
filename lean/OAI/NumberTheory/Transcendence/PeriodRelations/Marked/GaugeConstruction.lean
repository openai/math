module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GaugeMatrix
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GenericPeriods
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.SparseGauge

/-!
# Crossing argument: constructing the gauge

Use all seed panels: coming from families of cells with
dR classes giving generic frames. Their crossing matrices satisfy
the sparse gauge test, since the arrows and dR relations spread,
with stepwise Betti matrices.

Thus the crossing matrices come from a generic gauge.
In particular they're invertible. This implies the dR frames work
on every fiber after enlarging models.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry CategoryTheory MonoidalCategory
open Matrix Filter Cell Geo Tame ModelQ ConstructibleMaps
open scoped Kronecker

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ}
variable {M N : ModelQ k} {X Y : Cell (SchFT M)}
variable {i j l : ℤ}
variable {m n p : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [DecidableEq p] [Fintype p]

class CrossKit : Prop extends SpreadKit, KunB,
    GaugeRigidity, Gm.PeriodDlog where
  an : Betti.AnRegular

theorem CrossKit.of_hypotheses [SpreadKit] [Betti.AnRegular] [KunB]
    [GaugeRigidity] [Gm.PeriodDlog] : CrossKit := { an := inferInstance }

variable [CrossKit]

namespace Seed

variable (u : Seed X i m)

def panel : Panel M m where
  Q v := (u.r.gauge v.s v.t v.g).val * u.Q v.c
  unit s := (u.r.gauge s M.inc 1).isUnit.mul (u.unit_Q s)

lemma panel_restrict {e : M ≤ N} (x' : Fiber X (into e)) :
    (u.restrict x').panel = u.panel.restrict e := by
  refine Panel.ext (funext fun v => ?_)
  dsimp only [panel,Panel.restrict]
  rw [restrict_Q]
  dsimp only [restrict]
  rw [BFrame.restrict_gauge]
  rfl

lemma related (P : Panel M n) (f : (Sp M).pt ℂ → Matrix m n ℂ)
    (st : Step f) (rat : ∀ c, AbsoluteMat (f c)) (z : n → X.HN i)
    (sq : ∀ v : Visit M,
      f v.pt * P.Q v = (u.r.gauge v.s v.t v.g).val * u.r.cols z v.c) :
    Panel.Related P u.panel f := by
  obtain ⟨N,e,D,h⟩ := u.express z
  refine ⟨st,rat,N,e,D, fun v => ?_⟩
  rw [sq,show (v.res e).c = v.c.comp (into e) from rfl, h, ← Matrix.mul_assoc]
  rfl

lemma related_pull (w : Seed Y i n) (f : X ⟶ Y) :
    Panel.Related w.panel u.panel (u.r.pull w.r f) := by
  refine u.related _ _ (u.r.pull_step ..)
    (fun c => .of_rat fun _ _ => ⟨_,rfl⟩) (fun a => pullN i f (w.w a)) ?_
  intro v
  rw [u.r.pull_cols w.r]
  dsimp only [panel,Q,Visit.pt,Visit.c]
  rw [← Matrix.mul_assoc,BFrame.pull_gauge,Matrix.mul_assoc]

lemma related_shift (w : Seed (X.shift l) j n) (h : l+i=j) :
    Panel.Related w.panel u.panel (u.r.shift w.r h) := by
  obtain ⟨z,hz⟩ := u.r.shift_cols w.r h w.w
  refine u.related _ _ (u.r.shift_step ..)
    (fun c => .of_rat fun _ _ => ⟨_,rfl⟩) z ?_
  intro v
  rw [hz]
  dsimp only [panel,Q,Visit.pt,Visit.c]
  rw [← Matrix.mul_assoc,BFrame.shift_gauge,Matrix.mul_assoc]

lemma related_cross (w : Seed Y j n) (p' : Seed (X ⊗ Y) l p) (h : i+j=l) :
    Panel.Related (u.panel.tensor w.panel) p'.panel (p'.r.cross u.r w.r h) := by
  obtain ⟨z,hz⟩ := u.r.cross_cols p'.r w.r h u.w w.w
  refine p'.related _ _ (p'.r.cross_step ..)
    (fun c => .of_rat fun _ _ => ⟨_,rfl⟩) z ?_
  intro v
  rw [hz]
  dsimp only [Panel.tensor,panel,Q,Visit.pt,Visit.c]
  rw [mul_kronecker_mul, ← Matrix.mul_assoc,BFrame.cross_gauge,Matrix.mul_assoc]

lemma crossing_pull_here (d : Duo s)
    (w : Seed Y i n) (x : Fiber X M.inc) (y : Fiber Y M.inc)
    (f : X ⟶ Y) :
    let C := pullMat s (x.map y f) (w.r.fiber s y) (u.r.fiber s x)
    C * w.panel.crossing d = u.panel.crossing d * C := by
  dsimp only
  rw [← u.r.pull_fiber]
  exact (u.related_pull w f).crossing d

lemma crossing_pull (d : Duo s)
    {V : Cell (SchFT N)}
    (w : Seed V i n) (x : Fiber X M.inc) (y : Fiber V N.inc)
    (f : x.cell ⟶ y.cell) :
    let C := pullMat s f (w.r.fiber s y) (u.r.fiber s x)
    C * w.panel.crossing d = u.panel.crossing d * C := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨J,ex,ey,h⟩ := ((eventually_ge_atTop M).and
    ((eventually_ge_atTop N).and (spread_map x y f))).exists
  let x' := Fiber.std X (into ex)
  let y' := Fiber.std V (into ey)
  obtain ⟨g,rfl⟩ := h ex ey x' y'
  have eq := (u.restrict x').crossing_pull_here d (w.restrict y') (x'.gen x) (y'.gen y) g
  dsimp only at eq
  rw [panel_restrict,panel_restrict,Panel.crossing_restrict,Panel.crossing_restrict] at eq
  dsimp only [restrict,Fiber.gen] at eq
  rw [BFrame.restrict_lift, BFrame.restrict_lift] at eq <;> try rfl
  exact eq

abbrev tile (d : Duo s) (x : Fiber X M.inc) : Tile s x.cell i where
  n := m
  b := u.r.fiber s x
  A := u.panel.crossing d

end Seed

namespace Duo

inductive Has (d : Duo s) : ∀ {X : Cell (SchFT k)} {i : ℤ}, Tile s X i → Prop
| of {M : ModelQ k} {X : Cell (SchFT M)} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
  (u : Seed X i n) (x : Fiber X M.inc) : Has d (u.tile d x)

variable [Nonempty (ModelQ k)] (d : Duo s)

lemma nonzero :
    ∃ z : Tile s (Cell.single (Gm k)) 1, d.Has z ∧ z.A ≠ 0 := by
  obtain ⟨M⟩ := (inferInstance : Nonempty (ModelQ k))
  obtain ⟨X,x,u,e,hQ,_⟩ := seed_gm M
  rw [← e]
  have h : IsUnit (u.panel.crossing d) :=
    (u.panel.crossing_unit d).mpr ((u.panel.transfer_unit d.R).mpr
      (.of_forall fun a => by
        dsimp only [Seed.panel]
        rw [hQ]
        exact (Units.isUnit _).mul (Units.isUnit _)))
  exact ⟨_,.of u x,h.ne_zero⟩

def test : GaugeTest s where
  has := Has d
  enough X h i := by
    obtain ⟨_,_,x,rfl,⟨_,⟨u⟩⟩,_⟩ := h.seed_shift i i 0
    exact ⟨_,.of u x⟩
  pull {X Y i} f {x y} hx hy := by
    cases hx with | of u x =>
    cases hy with | of w y =>
    exact u.crossing_pull d w x y f
  shift {X} hX {t i j} h := by
    obtain ⟨_,_,x,rfl,⟨_,⟨u⟩⟩,_,⟨w⟩⟩ := hX.seed_shift j i t
    refine ⟨_,_,.of u x,.of w (x.shift _), ?_⟩
    dsimp only [Seed.tile]
    rw [← BFrame.shift_fiber]
    exact (u.related_shift w h).crossing d
  cross {X Y} hX hY {i j l} h := by
    obtain ⟨_,_,_,x,y,rfl,rfl,⟨_,⟨u⟩⟩,⟨_,⟨w⟩⟩,_,⟨z⟩⟩ := hX.seed_tensor hY i j l
    refine ⟨_,_,_,.of u x,.of w y,.of z (x.tensor y),?_⟩
    dsimp only [Seed.tile]
    rw [← Panel.crossing_tensor, ← BFrame.cross_fiber]
    exact (u.related_cross w z h).crossing d
  nonzero := d.nonzero

end Duo

namespace Duo

variable (d : Duo s)

lemma gauge_exists :
    ∃ g : Gauge s, ∀ {M : ModelQ k} {X : Cell (SchFT M)} {i : ℤ}
      {n : Type} [DecidableEq n] [Fintype n] (u : Seed X i n),
      u.panel.crossing d = (u.r.gauge s M.inc g).val := by
  rcases isEmpty_or_nonempty (ModelQ k) with h|h
  · exact ⟨1,fun {M} => (h.false M).elim⟩
  have := CrossKit.an
  obtain ⟨g,hg⟩ := d.test.satisfied
  refine ⟨g,?_⟩
  intro M X i n _ _ u
  exact (hg (show d.Has _ from .of u (.std _ _))).symm

def gauge : Gauge s := d.gauge_exists.choose

lemma crossing_seed (u : Seed X i m) :
    u.panel.crossing d = (u.r.gauge s M.inc d.gauge).val :=
  d.gauge_exists.choose_spec u

end Duo

lemma Seed.unit_over (u : Seed X i m) :
    ∃ (N : ModelQ k) (e : M ≤ N),
      ∀ c : N →+* ℂ, IsUnit (u.Q (c.comp (into e))) := by
  obtain ⟨s⟩ := M.complex
  let P (_ : k →+* ℂ) (v : Visit M) := IsUnit (u.Q v.c)
  have pass (L : TuneGen s) (R : Tune s) (h : Run.Match L.tune.toRun R.toRun) :
      ∀ᶠ i in edge, P (L.t i) (R.visit M i) := by
    let d : Duo s := ⟨L,R,h,RingHom.id _⟩
    have e := u.panel.transfer_unit d.R
    rw [← u.panel.crossing_unit d,d.crossing_seed] at e
    exact (e.mp (Units.isUnit _)).mono fun _ hu => (IsUnit.mul_iff.mp hu).2
  obtain ⟨N,e,_,_,h⟩ := TuneGen.compact s P pass
  exact ⟨N,e,fun c => h (.complex c)⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
