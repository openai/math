module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Rescaling
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Fibers
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.RationalModel
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Template
public import OAI.NumberTheory.Transcendence.Curves.Localization.CarrierSpec

/-!
# Family premeasurement script

Internal API (Paper 3). Assembly goal: `Scripting` (below).

A Script is over a base B receiving the ring A parametrizing the
measurement target (a Template). Here B will be a finite type
ℚ-algebra. It contains static premeasurement geometry (`Rig`).
Each specialization of B gives a premeasurement. The discrete data
to use it for arithmetic applications are controlled by finite tables.

In detail:

* There is a Step function of the point of B returning a `Panel`.
* This has premeasurement parameters (shape and read matrices).
  It also returns monodromy matrices and cusp marks along polygons,
  with the dependence on vertices/base points given by Step functions!
* The specification is already stated with the freedom to use
  **rescaled** premeasurements. Precisely: given a scaled
  specialization of the scene, the panel is verified by one seat D,
  valid and stable at scaled anchor. This exhibits that the shadow
  system measures the target, twisted.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Matrix MumfordTate.M Curves Betti Groups Marked Tame

variable {i : Type}

structure Readout (i : Type) where
  shape : Shape
  twist : ℕ
  den : ℕ
  pos : 0 < den
  L : Matrix i shape.T ℤ
  R : Matrix shape.T i ℤ

abbrev Vertices (N : ℕ) := Fin (N+1) → ℂ

/-- A static set of output tables on polygons; usage:

* specialize at a point b of B and rescale the scene by a factor c;
* vertices v give a polygon p from scaled anchor to z (ordinary),
  w a loop q at z;
* `mon _ _ (b,c,v,w)` returns monodromy along q, using basis
  transported along p from scaled anchor;
* if z is small, `mark _ (b,c,v)` returns coordinates in this basis
  of a class coming from the cusp (transport staying small).
-/
structure Panel (B : Type) [CommRing B] (i : Type) extends Readout i where
  mon (N M : ℕ) : (Sp B).pt ℂ × ℂ × Vertices N × Vertices M → GL shape.I ℤ
  mark (N : ℕ) : (Sp B).pt ℂ × ℂ × Vertices N → (shape.I → ℤ)
  mon_step (N M : ℕ) : Step (mon N M)
  mark_step (N : ℕ) : Step (mark N)

/-- Static premeasurement geometry with toric beacon and algebraic anchor. -/
structure Rig (n r : ℕ) (B : Type) [CommRing B] extends Scene n r B where
  toric : FiniteMeasurement.Toric beacon
  degree : 2 ≤ d.natDegree
  a : B
  clear : IsUnit (d.eval a)

variable {n r : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {k : Type} [Field k]

namespace Rig

variable (Q : Rig n r B)

abbrev here (t : B →+* k) (c : kˣ) : k := (c⁻¹).val * t Q.a

lemma here_spec (t : B →+* k) (c : kˣ) :
    c.val * Q.here t c = t Q.a :=
  c.mul_inv_cancel_left _

lemma clear_point (b : B →+* ℂ) : b Q.a ∈ Q.plane b := by
  rw [Scene.mem_plane, Polynomial.eval₂_at_apply]
  exact (Q.clear.map b).ne_zero

/-- Scaled anchor. -/
abbrev anchor (s : k →+* ℂ)
    {t : B →+* k} {c : kˣ} {S : Scene n r k}
    (u : Q.toScene.Cart S t c) :
    S.plane s :=
  ⟨s (Q.here t c), by
    rw [← u.plane_iff rfl, ← map_mul, Q.here_spec]
    exact Q.clear_point (s.comp t)⟩

end Rig

/-- Edges of a polygon stay in the ordinary plane. -/
def Drawn {N : ℕ} {U : Set ℂ} (v : Fin (N+1) → U) : Prop :=
  ∀ j : Fin N, segment ℝ (v j.castSucc : ℂ) (v j.succ) ⊆ U

variable [StiffGeometry]

/-- A seat verifies both tables. -/
structure Panel.Verifies (P : Panel B i) (b : (Sp B).pt ℂ) (c : ℂ)
    {S : Scene n r A} {s : A →+* ℂ} {x : S.plane s} (D : Seat S P.shape s x) : Prop where
  mon {N M : ℕ} (v : Fin (N+1) → S.plane s) (w : Fin (M+1) → S.plane s)
    (hv : Drawn v) (hw : Drawn w) (z : S.plane s)
    (hx : x = v 0) (hy : z = v (Fin.last N)) (hz : z = w 0) (hz' : z = w (Fin.last M)) :
    (D.tr ((Kernel.polygon v).cast hx hy)).mon ((Kernel.polygon w).cast hz hz') =
      P.mon N M (b,c,(fun j => (v j : ℂ)), fun j => (w j : ℂ))
  mark {N : ℕ} (v : Fin (N+1) → S.plane s) (hv : Drawn v) (z : S.plane s)
    (hx : x = v 0) (hy : z = v (Fin.last N))
    (small : ∀ p ∈ S.poles s, p ≠ 0 → 2 * ‖(z : ℂ)‖ < ‖p‖) :
    ∃ η, FiniteMeasurement.Brought S s (2*‖(z : ℂ)‖) z η ∧ (D.tr ((Kernel.polygon v).cast hx hy)).coords η =
      P.mark N (b,c,fun j => (v j : ℂ))

variable [DecidableEq i] [Fintype i]

/-- Gauges see the target. -/
def Readout.Sees (R : Readout i)
    {s : k →+* ℂ} (X : GSys s R.shape.T) (Y : GSys s i) : Prop :=
  ∀ g : Gauge s,
    R.L.map (algebraMap ℤ ℂ) * (X.T g).val * R.R.map (algebraMap ℤ ℂ) =
    (R.den : ℂ) • ((Y.tateTwist (GSys.tate s) R.twist).T g).val

/-- Script on Spec B for measurement of a template over A.
Guarantee is for every scaled specialization, in every embedded field. -/
structure Script (T : Template A i) (f : A →+* B) where
  n : ℕ
  r : ℕ
  rig : Rig n r B
  panel : (Sp B).pt ℂ → Panel B i
  step : Step panel
  seat {k : Type} [Field k]
      (s : k →+* ℂ) {t : B →+* k} {c : kˣ}
      {S : Scene n r k} (u : rig.toScene.Cart S t c)
      (P : Panel B i) (hp : panel (Sp.pt (s.comp t)) = P) :
    ∃ D : Seat S P.shape s (rig.anchor s u),
      D.Valid ∧ D.Stable (rig.here t c) rfl ∧
      P.Sees (D.univ (rig.here t c) rfl) (T.gsys s (t.comp f)) ∧
      P.Verifies (Sp.pt (s.comp t)) (s c) D

/-- Scripts exist after enlarging the base ring in k (i.e.,
over a Zariski open patch). -/
class Scripting : Prop where
  exists_script [StiffGeometry]
    {A : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    {i : Type} [DecidableEq i] [Fintype i] (T : Template A i)
    {k : Type} [Field k] [CharZero k]
    (M : ModelQ k) (f : A →+* M) :
    ∃ (N : ModelQ k) (h : M ≤ N),
      Nonempty (Script T ((ModelQ.into h).comp f))

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
