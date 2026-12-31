module

public import OAI.NumberTheory.Langlands.LMS.CenterReg
public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.Groupoid
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.ConeContraction

/-!
# Entropy geometry on centered points

Registers given by any symmetric monoidal functor from the label groupoid.
Temperature translations are dummy; for actual application one can further
restrict, e.g., to the parallel set of anchors. Use `S.unCenter F` and
`S.asCenter F` to go between entropy states and centered points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

open Langlands

open Langlands.EN Langlands.Lab

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit} [CenterAPI.{0}]
  (S : LMS C) (F : SGFun K.groupoid (Row.core C))

def centerGeo : Geo K where
  carrier A := {x : S (F.row A) // S.Centered x}
  metric A := inferInstance
  zero _ := ⟨⟨0, S.cen.zero⟩⟩
  complete A := (S.cen.closed (F.row A)).completeSpace_coe
  cat A := by exact GeoConvex.cat (S.cen.convex (F.row A))
  unit := ⟨fun x y => Subtype.ext (S.eq_of_centered_regUnit F x.2 y.2)⟩
  act e x := ⟨S.act (F.iso e) x.1, S.cen.act _ x.2⟩
  prod x y := ⟨S.regMul F x.1 y.1, S.centered_regMul F x.2 y.2⟩
  rate _ := 0
  translate x _ := x
  longitude _ := 0
  act_refl {A} x := Subtype.ext <| show S.act (F.iso (.id A)) x.1 = x.1 from by
    rw [F.iso_id, S.act_refl]
  act_trans e f x := Subtype.ext <|
    show S.act (F.iso (.seq e f)) x.1 = S.act (F.iso f) (S.act (F.iso e) x.1) from by
    rw [F.iso_seq, S.act_trans]
  act_zero e := Subtype.ext (S.act_zero (F.iso e))
  dist_act e x y := S.cen.dist_act (F.iso e) x.1 y.1
  act_prod e f x y := Subtype.ext (S.act_regMul F e f x.1 y.1)
  act_assoc x y z := Subtype.ext (S.act_regMul_assoc F x.1 y.1 z.1)
  act_swap x y := Subtype.ext (S.act_regMul_braid F x.1 y.1)
  act_unit x := Subtype.ext (S.act_regMul_rUnit F x.1)
  prod_zero A B := Subtype.ext (S.regMul_zero_zero F A B)
  dist_prod x x' y y' := S.dist_regMul_sq F x.2 x'.2 y.2 y'.2
  longitude_zero _ := rfl
  translate_add _ _ _ := rfl
  dist_translate _ _ _ := by simp
  act_translate _ _ _ := rfl
  translate_prod _ _ _ := rfl
  anchor_control {A B} e _ _ _ _ := Subtype.ext <| show
      S.act (F.iso e) (S.regMul F (A := A) (B := B) 0 0) =
        S.regMul F (A := A) (B := B) 0 0 from by
    rw [S.regMul_zero_zero]
    exact S.act_zero (F.iso e)

variable {A B : Lab K}

/-- The isometry into the system. -/
def unCenter (x : State (S.centerGeo F) A) : S (F.row A) := x.1

/-- Its inverse on centered points. -/
def asCenter (x : S (F.row A)) (hx : S.Centered x) : State (S.centerGeo F) A :=
  ⟨x, hx⟩

theorem centered_unCenter (x : State (S.centerGeo F) A) : S.Centered (S.unCenter F x) :=
  x.2

@[simp] theorem unCenter_asCenter (x : S (F.row A)) (hx : S.Centered x) :
    S.unCenter F (S.asCenter F x hx) = x := rfl

@[simp] theorem asCenter_unCenter (x : State (S.centerGeo F) A) :
    S.asCenter F (S.unCenter F x) (S.centered_unCenter F x) = x := rfl

theorem range_unCenter : Set.range (S.unCenter F (A := A)) = {x | S.Centered x} := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact S.centered_unCenter F y,
    fun h => ⟨S.asCenter F x h, rfl⟩⟩

@[simp] theorem unCenter_zero : S.unCenter F (0 : State (S.centerGeo F) A) = 0 := rfl

@[simp] theorem unCenter_push (e : Gate A B) (x : State (S.centerGeo F) A) :
    S.unCenter F (push e x) = S.act (F.iso e) (S.unCenter F x) := rfl

@[simp] theorem unCenter_tens (x : State (S.centerGeo F) A) (y : State (S.centerGeo F) B) :
    S.unCenter F (x ⊗ₑ y) =
      S.regMul F (S.unCenter F x) (S.unCenter F y) := rfl

theorem isometry_unCenter (A : Lab K) : Isometry (S.unCenter F (A := A)) :=
  Isometry.of_dist_eq (fun _ _ => rfl)

@[simp] theorem dist_unCenter (x y : State (S.centerGeo F) A) :
    dist (S.unCenter F x) (S.unCenter F y) = dist x y := rfl

@[simp] theorem unCenter_inj {x y : State (S.centerGeo F) A} :
    S.unCenter F x = S.unCenter F y ↔ x = y :=
  (S.isometry_unCenter F A).injective.eq_iff

theorem unCenter_injective : Function.Injective (S.unCenter F (A := A)) :=
  (S.isometry_unCenter F A).injective

@[simp] theorem rate_centerGeo (A) : (S.centerGeo F).rate A = 0 := rfl

@[simp] theorem warm_centerGeo (x : State (S.centerGeo F) A) (t : ℝ) :
    warm x t = x := rfl

@[simp] theorem anchor_centerGeo (A) (t : ℝ) : anchor (S.centerGeo F) A t = 0 := rfl

@[simp] theorem lon_centerGeo (x : State (S.centerGeo F) A) : lon x = 0 := rfl

instance [S.Cone] : IsCone (S.centerGeo F) where
  cone A := (S.isometry_unCenter F A).catCone_of_dilate rfl (by
    intro x r _
    rw [range_unCenter]
    exact S.cen.dilate r (S.centered_unCenter F x))

@[simp] theorem unCenter_dilate [S.Cone] (x : State (S.centerGeo F) A) (t : ℝ) :
    S.unCenter F (dilate t x) = dilate t (S.unCenter F x) :=
  (S.isometry_unCenter F A).dilate rfl t x

end OAI.NumberTheory.Langlands.LMS
