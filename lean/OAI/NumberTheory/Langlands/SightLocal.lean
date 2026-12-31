module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder
public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.PassiveLift
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Local enhancement of a recorder, giving passive cabinets

We allow padding: for cabinet alphabet Ω, use the row of Ω × Ξ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Geometry.Langlands

variable {K : LabelKit} {G : Geo K} {A : Lab K}

/-- Solid screens stay solid if mapped through a BT embedding. -/
theorem Screen.Solid.map {X Y : BTProb} {s : Screen G A X} (hs : s.Solid)
    {s' : Screen G A Y} (f : X → Y) (hf : ∀ x, s'.view x = f (s.view x))
    (shift_f : ∀ x t, shift (f x) t = f (shift x t))
    (gap_f : ∀ x y, gap (f x) (f y) = gap x y)
    (dist_f : ∀ x y, dist (f x) (f y) = dist x y) : s'.Solid := by
  have zero_f : f 0 = 0 := by rw [← s.zero, ← hf, s'.zero]
  have tail_f (x y t) : tail₂ (f x) (f y) t = tail₂ x y t := by
    simp only [tail₂, sqGap, shift_f, gap_f]
  have disp_f (x y) : Langlands.displacement (f x) (f y) = Langlands.displacement x y :=
    displacement_eq _ _ (integrable_displacement x y) fun t => by
      rw [callPayoff_displacement, shift_f, gap_f]

  have normal {B} {r : Screen G B X} {r' : Screen G B Y}
      (hr : ∀ x, r'.view x = f (r.view x)) {x} (hx : r.Normal x) : r'.Normal x :=
    ⟨by rw [Screen.Tight, hr, ← zero_f, dist_f]; exact hx.tight,
     by rw [hr, ← zero_f, disp_f]; exact hx.gaussian⟩
  refine ⟨fun q t => normal hf (hs.normal q t), fun B e => ?_⟩
  have pull (x) : (s'.pull e).view x = f ((s.pull e).view x) := hf _
  refine ⟨fun t => normal pull ((hs.guard B e).anchor_normal t), fun x l h t ht => ?_⟩
  have loss (z u) : (s'.pull e).loss z u = (s.pull e).loss z u := by
    rw [Screen.loss, Screen.loss, residual, residual, pull, pull, dist_f, ← zero_f, tail_f]
  simpa only [loss] using (hs.guard B e).bound x l h ht

variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
  {F : SGFun K.groupoid (Row.core C)}
  (L : LiftGeo G S F) (A B : Lab K)

namespace LiftGeo

def padScreen : Screen G A (S.prob (F.row (A.prod B))) where
  view x := L.map (x ⊗ₑ (0 : State G B))
  zero := by rw [zero_tens_zero, L.map_zero]
  hasResidual := by
    let p (x : State G A) := x ⊗ₑ (0 : State G B)
    refine ⟨fun x y => ?_, fun x y z => ?_⟩
    · simpa [p] using! (L.hasResidual _).dist_le (p x) (p y)
    · simpa [p, residual] using! (L.hasResidual _).triangle (p x) (p y) (p z)


def padKeys : (L.padScreen A B).Keys where
  act e := S.act (F.iso (e.prod (.refl B)))
  view e x := by
    change L.map (push e x ⊗ₑ (0 : State G B)) = S.act _ (L.map _)
    rw [← L.map_push, push_prod, push_zero]
  refl := (L.keys (A.prod B)).refl
  trans e f := (L.keys _).trans (e.prod (.refl B)) (f.prod (.refl B))
  zero e := S.act_zero _
  mono e := S.act_mono _
  map_shift e := S.act_shift _
  map_rk e := S.rk_act _

theorem padSolid [SolidAPI] : (L.padScreen A B).Solid := by
  let f (x : S (F.row A)) : S (F.row (A.prod B)) :=
    S.act (F.mulIso A B) (S.mul x 0)
  refine (L.solid A).map f (fun x => ?_) (fun x t => ?_) (fun x y => ?_) (fun x y => ?_)
  · change L.map _ = f _
    rw [L.map_tens, L.map_zero]
    rfl
  · change shift (S.act _ _) _ = S.act _ _
    rw [← S.act_shift, ← S.shift_mul]
  · change gap (S.act _ _) (S.act _ _) = _
    rw [S.gap_act, S.gap_mul_left]
  · change dist (S.act _ _) (S.act _ _) = _
    rw [S.dist_act, S.dist_mul_left]

end LiftGeo
end OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder
open EN ArithmeticGeometry.Langlands.Adic

variable {C : Ac.{0}} [Tensor C] [Rows C]
  {V : Type} {n : V → ℝ} {S : LMS.Stage C n} {ρ : ℝ}

/-- Local passive geometry with compatible lifting of anchors. -/
structure Local (R : Recorder S ρ) (v : V) [Env] (p : ℕ) [Fact p.Prime] where
  G : Geo finiteKit
  [control : Control G]
  [split : Split G]
  rate (A) : G.rate A = ρ * logCard A
  chip (s : ℝ) : WChip G p .base s
  lift : LiftGeo G (S.L v) R.reg
  sun_anchor (A t) : S.R v (R.lift.map (anchor R.gen A t)) = lift.map (anchor G A t)

attribute [instance] Local.control Local.split

def Local.cab [Env] {p : ℕ} [Fact p.Prime] {R : Recorder S ρ} {v}
    [LiftGeo.SolidAPI] (D : R.Local v p)
    (Ω Ξ : Type) [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ] :
    Cabinet Ω p ρ where
  G := D.G
  rate := D.rate
  chip := D.chip
  X := (S.L v).prob (R.reg.row (.ofFinite (Ω × Ξ)))
  screen := D.lift.padScreen (.ofFinite Ω) (.ofFinite Ξ)
  keys := D.lift.padKeys _ _
  solid := D.lift.padSolid _ _

section

variable [Env] {p : ℕ} [Fact p.Prime] {R : Recorder S ρ} {v}
  [LiftGeo.SolidAPI] (D : R.Local v p)
  (Ω Ξ : Type) [Finite Ω] [Nonempty Ω] [Finite Ξ] [Nonempty Ξ]

theorem Local.screen_view (x : State D.G (.ofFinite Ω)) :
    (D.cab Ω Ξ).screen.view x = D.lift.map (x ⊗ₑ (0 : State D.G (.ofFinite Ξ))) :=
  rfl

theorem Local.pull (e w U) :
    ((D.cab Ω Ξ).signals.pull e w U).val.val = (S.L v).act
      (R.reg.iso (x := Lab.ofFinite (Ω × Ξ)) (y := Lab.ofFinite (Ω × Ξ))
        ⟨(e.prodCongr (.refl Ξ)).symm, trivial⟩) U.val.val :=
  rfl

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Recorder
