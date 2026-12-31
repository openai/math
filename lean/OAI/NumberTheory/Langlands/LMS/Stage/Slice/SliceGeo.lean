module

public import OAI.NumberTheory.Langlands.LMS.Stage.Slice
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
import OAI.NumberTheory.Langlands.LMS.Stage.Anchor.AnchorOps
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.NumberTheory.Langlands.ConvexSet

/-!
# Building the plot

The underlying spaces are closed convex subsets of centered points.
A slice is preserved under glides by closedness and convexity.
Anchor control comes from that for the Stage anchor, transported
to other temperatures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}

namespace Slice

variable {a : S.Anchor K} (R : Slice a) (p : RefSite V)

theorem keep_zero (A) : R.keep p (0 : S.sys p (a.reg.row A)) :=
  a.orbit_zero p A ▸ R.orbit p A 0

theorem glide {x : S.sys p (a.reg.row A)} (hx : R.keep p x) (t) :
    R.keep p (a.glide p x t) :=
  a.glide_mem p (R.closed p A) (R.convex p A) (R.orbit p A) hx t

variable [CenterAPI.{0}] [JTheory.{0}]

private def geo : Geo K where
  carrier A := {x : S.sys p (a.reg.row A) // R.keep p x ∧ a.Parallel p x}
  metric A := inferInstance
  zero A := ⟨⟨0, R.keep_zero p A, a.parallel_zero p A⟩⟩
  complete A := ((R.closed p A).inter (a.closed_parallel p A)).completeSpace_coe
  cat A := ((R.convex p A).inter (a.convex_parallel p A)).cat
  unit := ⟨fun x y => Subtype.ext ((S.sys p).eq_of_centered_regUnit a.reg
    (R.centered x.2.1) (R.centered y.2.1))⟩
  act e x := ⟨_, R.act e x.2.1, x.2.2.act e⟩
  prod x y := ⟨_, R.prod x.2.1 y.2.1, x.2.2.prod y.2.2⟩
  rate := a.rate
  translate x t := ⟨_, R.glide p x.2.1 t, x.2.2.glide t⟩
  longitude x := a.lon p x.1

  act_refl {A} x := Subtype.ext <| show (S.sys p).act (a.reg.iso (.id A)) x.1 = x.1 from by
    rw [a.reg.iso_id, (S.sys p).act_refl]
  act_trans e f x := Subtype.ext <|
    show (S.sys p).act (a.reg.iso (.seq e f)) x.1 = (S.sys p).act (a.reg.iso f) ((S.sys p).act (a.reg.iso e) x.1) from by
    rw [a.reg.iso_seq, (S.sys p).act_trans]
  act_zero e := Subtype.ext ((S.sys p).act_zero (a.reg.iso e))
  dist_act e x y := (S.sys p).cen.dist_act (a.reg.iso e) x.1 y.1
  act_prod e f x y := Subtype.ext ((S.sys p).act_regMul a.reg e f x.1 y.1)
  act_assoc x y z := Subtype.ext ((S.sys p).act_regMul_assoc a.reg x.1 y.1 z.1)
  act_swap x y := Subtype.ext ((S.sys p).act_regMul_braid a.reg x.1 y.1)
  act_unit x := Subtype.ext ((S.sys p).act_regMul_rUnit a.reg x.1)
  prod_zero A B := Subtype.ext ((S.sys p).regMul_zero_zero a.reg A B)
  dist_prod x x' y y' := (S.sys p).dist_regMul_sq a.reg
    (R.centered x.2.1) (R.centered x'.2.1) (R.centered y.2.1) (R.centered y'.2.1)
  longitude_zero A := a.lon_zero p A
  translate_add x s t := Subtype.ext (x.2.2.glide_glide s t)
  dist_translate x y t := x.2.2.dist_sq y.2.2 t
  act_translate e x t := Subtype.ext (x.2.2.act_glide e t)
  translate_prod x y t := Subtype.ext
    (x.2.2.glide_prod y.2.2 (R.centered x.2.1) (R.centered y.2.1) t)
  anchor_control {A B} e he s t ht := Subtype.ext (by
    have h := a.control_orbit p e he s t ht
    rw [← a.glide_origin, ← a.glide_origin] at h
    exact h)

private def solar : EN.Solar (R.geo .gen) (R.geo p) where
  app x := ⟨_, R.sun p x.2.1, x.2.2.sun p⟩
  norm x := (S.sun p).dist_zero x.1
  dist_le x y := (S.sun p).dist_le x.1 y.1
  map_push e x := Subtype.ext ((S.sun p).map_act _ x.1)
  map_tens x y := Subtype.ext <| show S.sun p (S.G.regMul a.reg x.1 y.1) =
      (S.sys p).regMul a.reg (S.sun p x.1) (S.sun p y.1) from by
    rw [regMul, (S.sun p).map_act, (S.sun p).map_mul, regMul]
  map_warm x t := Subtype.ext (x.2.2.sun_glide p t)

private def world : World K V where
  gen := R.geo .gen
  loc v := R.geo (.loc v)
  sun v := R.solar (.loc v)
  wt := n
  height x := S.ht.h x.1

private def map : ∀ p, State (R.world.geo p) A → S.sys p (a.reg.row A)
  | .gen, x => x.1
  | .loc _, x => x.1

theorem exists_plot : Nonempty (Plot R) := by
  exact ⟨{
    W := R.world
    wt := rfl
    rate p A := by cases p <;> rfl
    map p := R.map p
    range p A := by
      cases p <;>
        exact Set.ext fun _ =>
          ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
    dist_map p := by cases p <;> exact fun _ _ => rfl
    map_zero p := by cases p <;> exact fun _ => rfl
    map_push p := by cases p <;> exact fun _ _ => rfl
    map_tens p := by cases p <;> exact fun _ _ => rfl
    map_warm p := by cases p <;> exact fun _ _ => rfl
    lon_map p := by cases p <;> exact fun _ => rfl
    map_sunAt p := by cases p <;> exact fun _ => rfl
    h_map _ := rfl
  }⟩

end Slice
end OAI.NumberTheory.Langlands.LMS.Stage
