module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.BettiBasis
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMat
import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodCross

import OAI.NumberTheory.Transcendence.MumfordTate.Example.Period

/-!
# Period columns

For any tuple of sections, its period columns in a Betti marking.
Operations, and lifting relations to de Rham.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations

open AlgebraicGeometry CategoryTheory MonoidalCategory Module
open Cell Geo Matrix
open scoped Kronecker
open Marked

variable {A B : Type} [CommRing A] [CommRing B]
variable {k : Type} [Field k] (s : k →+* ℂ)
variable {X Y : Cell (SchFT A)} {i j d : ℤ}
variable {m n p a : Type}

namespace Tame.BFrame

variable [SpreadKit]
variable {t : A →+* k} (x : Fiber X t) (y : Fiber Y t)
    (r : BFrame X i m) (w : a → X.HN i)

def data : x.cell.Frames s i m :=
  Frames.ofB (r.fiber s x)

def matrix : Matrix m a ℂ :=
  (r.data s x).bcBasis.toMatrix (fun j => x.cell.period s i (x.evalN i (w j)))

variable [Fintype m]

lemma reads :
    Expresses (r.matrix s x w)
      (fun j => x.cell.period s i (x.evalN i (w j))) (r.data s x).bc :=
  (Expresses.basis ..).congr_right (r.data s x).bcBasis_apply

lemma deduce {C : Matrix m a ℂ}
    (h : Expresses C (fun j => x.cell.period s i (x.evalN i (w j))) (r.data s x).bc) :
    r.matrix s x w = C :=
  (r.reads ..).unique h (r.data s x).formsBasis_bc.linearIndependent

def cols (c : A →+* ℂ) : Matrix m a ℂ :=
  r.matrix (RingHom.id ℂ) (Fiber.std X c) w

lemma cols_fiber : r.cols w (s.comp t) = r.matrix s x w := by
  let z := x.lift (Fiber.std X (s.comp t)) s rfl
  rw [cols, ← x.comp'_lift (Fiber.std X _) s rfl]
  let h : (RingHom.id ℂ).comp s = s := rfl
  apply deduce
  refine ((r.reads s x w).map (z.π.pullB ℂ i (hol_pt_comp h))).congr ?_ ?_
  · intro j
    rw [← z.π.period_pullD i h, Fiber.pullD_evalN]
  · intro j
    dsimp only [Frames.bc, data, Frames.ofB]
    rw [r.fiber_comp' s x h]
    exact (z.π.postS_pullB ..).symm

lemma cols_linear (w' : n → X.HN i) [Fintype n] (D : Matrix n a A)
    (h : Expresses D w w') (c : A →+* ℂ) :
    r.cols w c = r.cols w' c * D.map c := by
  let z := Fiber.std X c
  exact r.deduce _ z w
    ((h.mapₛₗ ((z.cell.period (RingHom.id ℂ) i).comp (z.evalN i))).trans
      (r.reads ..))

lemma unit_cols_iff [DecidableEq m] (w : m → X.HN i) :
    IsUnit (r.cols w (s.comp t)) ↔ FormsBasis k (fun j => x.evalN i (w j)) := by
  rw [r.cols_fiber s x]
  have hd := (r.data s x).formsBasis_bc
  constructor
  · rintro ⟨u,hu⟩
    refine FormsBasis.of_map_bc_field (x.cell.isBC_period s i)
      (Expresses.formsBasis (g := u) ?_ hd)
    rw [hu]
    exact r.reads ..
  · intro h
    exact ⟨_, (r.deduce s x w
      ((h.map_bc (x.cell.isBC_period s i)).expresses hd)).symm⟩

lemma cols_restrict [QBase (Sp B)] {u : A →+* B} (z : Fiber X u) (c : B →+* ℂ) :
    (r.restrict z.cart).cols (fun j => z.π.pullN i (w j)) c = r.cols w (c.comp u) := by
  let y := Fiber.std z.cell c
  rw [show c.comp u = (RingHom.id ℂ).comp (c.comp u) from rfl,
    r.cols_fiber _ (z.comp y)]
  apply deduce
  refine (r.reads _ (z.comp y) w).congr ?_ ?_
  · intro j
    rw [Fiber.evalN_comp]
  · intro j
    dsimp only [data]
    rw [restrict_fiber]

variable [Fintype n] [DecidableEq n]

lemma pull_cols (q : BFrame Y i n) (f : X ⟶ Y) (v : a → Y.HN i) (c : A →+* ℂ) :
    r.cols (fun j => pullN i f (v j)) c = r.pull q f (Sp.pt c) * q.cols v c := by
  let x := Fiber.std X c
  let y := Fiber.std Y c
  rw [show Sp.pt c = Sp.pt ((RingHom.id ℂ).comp c) from rfl, r.pull_fiber _ x y]
  refine r.deduce _ x _ ?_
  have hv := (q.reads (RingHom.id ℂ) y v).map (pullB _ ℂ i (x.map y f))
  refine (hv.trans (Frames.expresses_pull _ _ (r.data _ x))).congr_left ?_
  intro j
  rw [← period_pullD, Fiber.pullD_map_evalN]

lemma shift_cols (r : BFrame X j m) (q : BFrame (X.shift d) i n)
    (h : d+j=i) (v : a → (X.shift d).HN i) :
    ∃ w, ∀ c : A →+* ℂ, r.cols w c = r.shift q h (Sp.pt c) * q.cols v c := by
  refine ⟨fun l => X.HShift (N A) h (v l), fun c => ?_⟩
  let s := RingHom.id ℂ
  let x := Fiber.std X c
  rw [show c = s.comp c from rfl, r.shift_fiber _ x, q.cols_fiber _ (x.shift d)]
  refine r.deduce s x _ ?_
  have hv := (q.reads s (x.shift d) v).map (x.cell.shiftB _ ℂ h).toLinearMap
  refine (hv.trans (Frames.expresses_shift _ _ (r.data _ x))).congr_left ?_
  intro l
  rw [LinearEquiv.coe_coe, ← period_shiftD]
  simp only [Fiber.evalN, LinearMap.coe_comp, Function.comp_apply, shiftD_fromN]
  rw [show x.cell.HShift (N ℂ) h ((x.shift d).π.pullN i (v l)) =
      x.π.pullN j (X.HShift (N A) h (v l)) from
    x.π.HShift_pull (Nbase c) h _]

lemma cross_cols [DecidableEq m] [Fintype p]
    (z : BFrame (X ⊗ Y) d p) (q : BFrame Y j n)
    (h : i+j=d) (u : m → X.HN i) (v : n → Y.HN j) :
    ∃ w, ∀ c : A →+* ℂ, z.cols w c =
      z.cross r q h (Sp.pt c) * (r.cols u c ⊗ₖ q.cols v c) := by
  refine ⟨fun l => ((Ncup A).cross.cell X Y).H h (u l.1) (v l.2), fun c => ?_⟩
  let s := RingHom.id ℂ
  let x := Fiber.std X c
  let y := Fiber.std Y c
  rw [show c = s.comp c from rfl, z.cols_fiber s (x.tensor y), z.cross_fiber _ x y]
  refine z.deduce _ (x.tensor y) _ ?_
  have hxy := (r.reads s x u).pair (q.reads s y v) (crossB _ ℂ h)
  refine (hxy.trans (Frames.expresses_cross h (r.data s x) (q.data s y) (z.data s (x.tensor y)))).congr_left ?_
  intro l
  rw [← period_crossD]
  congr 1
  simp only [Fiber.evalN, LinearMap.coe_comp, Function.comp_apply, crossD_fromN]
  exact congrArg _ ((((Ncup_base c).along_cross x.π y.π).H h _ _).symm)

end Tame.BFrame

namespace Marked.Frame
open Tame

variable [SpreadKit] [Fintype m] [DecidableEq m] (r : Frame X i m)

/-- Period columns via the presenting chart. -/
lemma via_cols {f : Y ⟶ X} {η : m → Y.HN i}
    (h : r.toDFrame.Shows f η) (q : BFrame Y i m) (c : A →+* ℂ) :
    q.cols η c =
      q.pull r.toBFrame f (Sp.pt c) * (((Template.cell r).period c)⁻¹).val := by
  let s := RingHom.id ℂ
  let x := Fiber.std X c
  let y := Fiber.std Y c
  rw [Template.period,
    show Sp.pt c = Sp.pt (s.comp c) from rfl, q.pull_fiber s y x]
  apply q.deduce
  let : Frames.PeriodBC := ⟨fun X s i => X.isBC_period s i⟩
  have he := (r.frames s x).expresses_period_inv.map (pullB _ ℂ i (y.map x f))
  refine (he.trans (Frames.expresses_pull _ _ (q.data s y))).congr_left ?_
  intro j
  rw [Frames.dc, ← period_pullD, frames_d, h.eqn]

end Marked.Frame

end OAI.NumberTheory.Transcendence.PeriodRelations
