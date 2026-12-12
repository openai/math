module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Realization
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase
public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Frame

/-!
# Realizations of marked Cells commute with fibers

The two frames are compatible along cartesian maps: for Betti by construction,
for de Rham by the roof condition. Realization systems thus agree for such
maps (after restricting to the common slot set).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked

open AlgebraicGeometry CategoryTheory Module
open Geo Cell Groups Matrix MumfordTate

variable {A B : Type} [CommRing A] [CommRing B] {X : Cell (SchFT A)}
variable {i : ℤ} {n : Type} (r : Frame X i n)
variable {k l : Type} [Field k] [Field l]
variable (s : k →+* ℂ) {t : A →+* k}

namespace Frame

lemma frames_b (x : Fiber X t) {a : (Sp A).pt ℂ}
    (h : (Sp.map t).pt (Sp.pt s) = a) (j : n) :
    (r.frames s x).b j = x.π.pullB ℚ i h (r.b a j) := by
  subst a
  rw [frames, Basis.map_apply]
  rfl

lemma frames_d (x : Fiber X t) : (r.frames s x).d = r.d s x := rfl

section Restrict

variable [Algebra ℚ B] [Algebra.FiniteType ℚ B] {u : A →+* B}

/-- Pull back markings. -/
def restrict (x : Fiber X u) : Frame x.cell i n where
  toBFrame := r.toBFrame.restrict x.cart
  toDFrame := r.toDFrame.restrict x

lemma restricts (x : Fiber X u) : r.Restricts x (r.restrict x) := by
  intro k _ s t y
  refine Frames.ext ?_ rfl
  ext j
  have e := Fiber.square t u rfl
  rw [frames_b _ _ _ rfl, frames_b _ _ _ (Along.pt_comp' rfl rfl e)]
  unfold restrict
  rw [Tame.BFrame.restrict_apply _ _ rfl]
  exact (Along.pullB_comp' ℚ i rfl rfl _ e y.π x.π _).symm

end Restrict

lemma frames_comp' [DRComparison] (x : Fiber X t) {u : k →+* l} {s' : l →+* ℂ}
    (h : s'.comp u = s) (y : Fiber x.cell u)
    (v : A →+* l) (e : u.comp t = v) :
    r.frames s' (x.comp' y v e) = (r.frames s x).along y.cart h := by
  apply Frames.ext
  · ext j
    have em := Fiber.square u t e
    rw [Frames.along_b, frames_b _ s _ rfl,
      frames_b _ s' _ (Along.pt_comp' (hol_pt_comp h) rfl em)]
    exact Along.pullB_comp' ℚ i (hol_pt_comp h) rfl _ em y.π x.π _
  · ext j
    rw [Frames.along_d]
    exact DFrame.comp'_d ..

variable [DecidableEq n] [Fintype n]
variable {K L : IntermediateField ℚ ℂ}

lemma frames_obj [Comparison] {I : Type*} {R : FrameRule K I} (hR : R.Natural)
    (x : Fiber X t) {v : A →+* l} (y : Fiber X v)
    {s' : l →+* ℂ} (hl : LandsIn s' K)
    (u : k →+* l) (h : s'.comp u = s) (e : u.comp t = v) :
    R.obj (r.frames s' y) = R.obj (r.frames s x) := by
  rw [← x.comp'_lift y u e, frames_comp' _ s _ h]
  exact hR.obj_along _ _ hl _

private lemma archFiber [ArchTheory] (x : Fiber X t)
    {a : A →+* ℂ} (e : s.comp t = a) (y : Fiber X a) (K : IntermediateField ℚ ℂ) :
    (r.frames (RingHom.id ℂ) y).arch K = (r.frames s x).arch K := by
  have h : (r.frames (RingHom.id ℂ) y).arch ⊤ = (r.frames s x).arch ⊤ :=
    r.frames_obj s (archRule_natural _) x y .top s rfl e
  simpa only [Frames.restrict_arch] using congrArg (·.restrict K id) h

lemma gsys_res [Comparison] (x : Fiber X t)
    {v : A →+* l} (y : Fiber X v)
    {s' : l →+* ℂ} (u : k →+* l) (h : s'.comp u = s) (e : u.comp t = v)
    (g : Gauge s') :
    (r.gsys s x).T (Gauge.res u h g) = (r.gsys s' y).T g := by
  rw [← x.comp'_lift y u e]
  unfold gsys
  rw [frames_comp' _ s _ h]
  let z := x.lift y u e
  have hom : (((r.gsys s x).restrict ⊤ (Gauge.res u h))).IsHom
      (Cell.gsys z.cell s' i ((r.frames s x).along z.cart h).b) 1 := by
    rw [← (r.frames s x).pullMat_along z.cart h]
    exact Gauge.res_gsys ..
  have H := hom.comm g
  rw [Matrix.one_mul, Matrix.mul_one, RSys.restrict_T] at H
  exact Units.ext H

private lemma gsysEq [Comparison] (x y : Fiber X t) :
    r.gsys s x = r.gsys s y := by
  refine RSys.ext rfl (funext fun g => ?_)
  rw [← r.gsys_res s x x (RingHom.id k) rfl rfl g]
  exact r.gsys_res _ _ _ _ _ rfl _

variable [SysTheory] [Deep.AbsoluteComparison]

theorem sound : r.Sound where
  integral s _ x := Tame.cart_integral x.cart rfl (r.integral _)
  arch s s' _ _ h x x' K :=
    (r.archFiber s x h (Fiber.std ..) K).symm.trans (r.archFiber s' x' rfl _ K)
  period_cell s _ x := by
    rw [Template.period]
    exact congrArg RSys.P (r.archFiber s x rfl _ ⊤)
  gsys_cell s _ x := by
    rw [Template.gsys]
    exact r.gsysEq ..
  eval_cell {K} _ _ x := by
    rw [Template.eval]
    exact r.frames_obj _ (sysRule_natural _ (nf_le_qbar K)) x _ .val (RingHom.id K) rfl rfl

theorem cell_base [NumberField L] (h : K ≤ L) (t : A →+* K) :
    (Template.cell r).eval ((IntermediateField.inclusion h).toRingHom.comp t) =
      ((Template.cell r).eval t).base h := by
  rw [Template.eval, Template.eval, sys, sys, Frames.base_sys]
  exact r.frames_obj _ (sysRule_natural _ (nf_le_qbar L)) _ _ .val
    (IntermediateField.inclusion h).toRingHom rfl rfl

end Frame

/-! ## Restricting templates -/

variable [Algebra ℚ B] [Algebra.FiniteType ℚ B]
variable [DecidableEq n] [Fintype n]

namespace MarkChange
omit [Algebra ℚ B] [Algebra.FiniteType ℚ B]

variable (m : MarkChange A n) (u : A →+* B)

def restrict : MarkChange B n where
  b x := m.b ((Sp.map u).pt x)
  tame := m.tame.comp (SA.pt _)
  d := GeneralLinearGroup.map u m.d

lemma restrict_betti (s : B →+* ℂ) : (m.restrict u).betti s = m.betti (s.comp u) := by
  unfold betti
  dsimp only [restrict]
  rw [hol_pt_comp (rfl : s.comp u = _)]

lemma restrict_derham (s : B →+* ℂ) : (m.restrict u).derham s = m.derham (s.comp u) := by
  ext; rfl

end MarkChange

namespace Template

def restrict (u : A →+* B) :
    {n : Type} → [DecidableEq n] → [Fintype n] → Template A n → Template B n
  | _, _, _, @Template.cell _ _ _ _ _ _ _ r => .cell (r.restrict (Fiber.std _ u))
  | _, _, _, .tate => .tate
  | _, _, _, @Template.trivial _ _ _ _ _ => .trivial _
  | _, _, _, @Template.dual _ _ _ _ _ x => .dual (x.restrict u)
  | _, _, _, @Template.sum _ _ _ _ _ _ _ _ x y => .sum (x.restrict u) (y.restrict u)
  | _, _, _, @Template.tens _ _ _ _ _ _ _ _ x y => .tens (x.restrict u) (y.restrict u)
  | _, _, _, @Template.reindex _ _ _ _ _ _ _ _ x e => .reindex (x.restrict u) e
  | _, _, _, @Template.mark _ _ _ _ _ x m => .mark (x.restrict u) (m.restrict u)

omit [Algebra ℚ B] [Algebra.FiniteType ℚ B] in
lemma restricts_cell (h : r.Sound)
    {u : A →+* B} (x : Fiber X u) {r' : Frame x.cell i n}
    (e : r.Restricts x r') :
    (cell r).Restricts u (cell r') where
  eval {K} _ t := by
    rw [eval, h.eval_cell (x.comp (Fiber.std _ t)), Frame.sys, Frame.sys, e]
  period s := by
    let y := Fiber.std x.cell s
    have E : (cell r).period (s.comp u) =
        (r.frames (RingHom.id ℂ) (x.comp y)).period := h.period_cell (RingHom.id ℂ) (x.comp y)
    rw [E, period, e]
  gsys s t := by
    rw [gsys, h.gsys_cell s (x.comp (Fiber.std _ t)), Frame.gsys, Frame.gsys, e]

theorem restricts_of
    (hr : ∀ {X : Cell (SchFT A)} {i : ℤ}
      {n : Type} [DecidableEq n] [Fintype n] (r : Frame X i n), r.Sound)
    (T : Template A n) (u : A →+* B) :
    T.Restricts u (T.restrict u) := by
  induction T with
  | cell r =>
    rw [restrict]
    exact restricts_cell r (hr r) _ (r.restricts _)
  | tate | trivial =>
    constructor <;> intros <;> simp only [restrict, eval, period, gsys]
  | dual _ ih | reindex _ _ ih =>
    constructor <;> intros <;>
      simp only [restrict, eval, period, gsys, ih.eval, ih.period, ih.gsys]
  | sum _ _ ih ih' | tens _ _ ih ih' =>
    constructor <;> intros <;>
      simp only [restrict, eval, period, gsys, ih.eval, ih.period, ih.gsys,
        ih'.eval, ih'.period, ih'.gsys]
  | mark _ _ ih =>
    constructor <;> intros <;>
      simp only [restrict, eval, period, gsys, ih.eval, ih.period, ih.gsys,
        MarkChange.restrict_betti, MarkChange.restrict_derham, RingHom.comp_assoc]

theorem restricts [Core] (T : Template A n) (u : A →+* B) :
    T.Restricts u (T.restrict u) :=
  restricts_of Core.frame ..

end Template

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
