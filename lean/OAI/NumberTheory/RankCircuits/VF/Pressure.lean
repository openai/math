/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Pair
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Convex
public import OAI.NumberTheory.RankCircuits.VF.Second
public import OAI.NumberTheory.RankCircuits.WFlags.Cap

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open scoped HX.Sizes

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable [C.Compact]
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} (a : W.Bundle X X') (b : W.Bundle Y Y')

/-- Pressure at a cut; integrates to negative cost minus squared distance penalty
(up to endpoint terms independent of test flag). -/
def pressure (F : X.Flag) (c w : G.R) (U : X.Sub) :=
  a.d U + 2*c*F.moment U - w*U.dim

@[legal] theorem legal_pressure : Legal (@pressure G _ C _ H t W) := by unfold pressure; legal

variable (F : X.Flag) (c w : G.R)

omit [C.Compact] in
@[simp] theorem pressure_bot : a.pressure F c w ⊥ = 0 := by simp [pressure]

omit [C.Compact] in
@[simp] theorem pressure_top :
    a.pressure F c w ⊤ = a.vol + 2*c*F.tr - w*X.dim := by simp [pressure]

theorem pressure_max : ∃ U, ∀ V, a.pressure F c w V ≤ a.pressure F c w U := by
  have : Legal X' := a.legal_hot
  obtain ⟨x,_,h⟩ := (stocked_sub (fun _ : fixed Unit => X)).max (fun _ => a.pressure F c w) (by unfold pressure; rich)
  exact ⟨_, h (std ())⟩

/-- Maximum pressure. -/
def peak := a.pressure F c w (a.pressure_max F c w).choose

theorem peak_attain : ∃ U, a.pressure F c w U = a.peak F c w := ⟨_, rfl⟩

theorem pressure_le (U : X.Sub) : a.pressure F c w U ≤ a.peak F c w :=
  (a.pressure_max F c w).choose_spec _

theorem peak_nonneg : 0 ≤ a.peak F c w := by
  simpa using a.pressure_le F c w ⊥

@[legal] theorem legal_peak : Legal (@peak G _ C _ H t W _) := by
  legal_intro I X hx X' hx' a ha F hf c hc w hw
  obtain ⟨U,hu,h⟩ := (stocked_sub X).max (fun i => (a i).pressure (F i) (c i) (w i)) (by unfold pressure; rich)
  rw [show (fun i => (a i).peak (F i) (c i) (w i)) =
    (fun i => (a i).pressure (F i) (c i) (w i) (U i)) from funext fun i =>
      le_antisymm (h i _) ((a i).pressure_le ..)]
  legal

omit [C.Compact] in
theorem moment_grade (D : Y.Flag) (f : X ⟶ₕ Y) (U V) :
    F.moment U + D.moment V ≤ F.moment (f.stop U V) + D.moment (f.pass U V) + F.leak f D := by
  unfold Flag.moment; layer r
  have e := f.leak_stop_pass U (F.cut r) V (D.cut r)
  have s := Obj.Sub.leak_anti_right (f.stop U V)
    (show f.stop (F.cut r) (D.cut r) ≤ F.cut r from inf_le_left)
  have p := (f.pass U V).leak_triangle (f.pass (F.cut r) (D.cut r)) (D.cut r)
  rw [show (f.pass (F.cut r) (D.cut r)).leak (D.cut r) =
    (f.image (F.cut r)).leak (D.cut r) from by simp [Hom.pass,Obj.Sub.leak_eq]] at p
  unfold Obj.Sub.leak at *
  simp only [Flag.cut_zero]
  split <;> simp only [inf_top_eq, inf_bot_eq, Obj.Sub.dim_bot] <;>
    cash only [e,p,s,f.dim_stop_pass U V]

theorem pressure_grade [W.Graded] (D : Y.Flag) (f : X ⟶ₕ Y) (U V) (hc : 0 ≤ c) :
    a.pressure F c w U + b.pressure D c w V ≤ₐ[G.res t.h.v]
    a.pressure F c w (f.stop U V) + b.pressure D c w (f.pass U V) +
      a.pole b f + 2*c*F.leak f D := by
  have e :
      2*c*(F.moment U + D.moment V) - w*(U.dim+V.dim) ≤
      2*c*(F.moment (f.stop U V)+D.moment (f.pass U V)+F.leak f D)
      - w*((f.stop U V).dim+(f.pass U V).dim) := by
    rw [f.dim_stop_pass]
    gcongr ?_ * ?_ - ?_
    exact moment_grade ..
  have d :
      a.d U + b.d V ≤ₐ[G.res t.h.v] a.d (f.stop U V) + b.d (f.pass U V) + a.pole b f := by
    rtrop only [a.grade b f U V,t.gaps]
  unfold pressure
  ring_nf at e ⊢
  try ring_nf at d
  trop only [d,e]

omit [C.Compact] in
theorem pressure_shift (v : G.R) (U : X.Sub) :
    a.pressure F c v U - a.pressure F c w U = (w-v)*U.dim := by unfold pressure; ring

omit [C.Compact] in
theorem moment_delta {b : ℝˢ} (box : F.box b) (mb : G.Mod b) (U V : X.Sub) :
    |F.moment U - F.moment V| ≤ G.res b * U.delta V := by
  have i := box.moment_slope (inf_le_left (a:=U) (b:=V)) mb
  have j := box.moment_slope (inf_le_right (a:=U) (b:=V)) mb
  unfold Obj.Sub.delta Obj.Sub.leak
  rw [inf_comm V]
  cash

omit [C.Compact] in
theorem pressure_slope (hc : 0 ≤ c) {b : ℝˢ} (box : F.box b) (mb : G.Mod b) (U V : X.Sub) :
    |a.pressure F c w U - a.pressure F c w V - (a.d U - a.d V)| ≤
      (2*c*G.res b + |w|)*U.delta V := by
  have d : |U.dim - V.dim| ≤ U.delta V := by
    have p := U.leak_nonneg V
    have q := V.leak_nonneg U
    unfold Obj.Sub.delta
    unfold Obj.Sub.leak at *
    rw [inf_comm V] at *
    cash
  have := mul_le_mul_of_nonneg_left (moment_delta F box mb U V) (show 0 ≤ 2*c by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2*c by positivity), ← abs_mul] at this
  unfold pressure
  cash [abs_mul w (U.dim-V.dim)]

theorem pressure_super [W.Graded] (hc : 0 ≤ c) (U V : X.Sub) :
    a.pressure F c w U + a.pressure F c w V ≤ₐ[G.res t.h.v]
      a.pressure F c w (U ⊓ V) + a.pressure F c w (U ⊔ V) := by
  have e : 2*c*F.moment U - w*U.dim + (2*c*F.moment V - w*V.dim) ≤
      2*c*F.moment (U ⊓ V) - w*(U ⊓ V).dim +
      (2*c*F.moment (U ⊔ V) - w*(U ⊔ V).dim) := by
    cash [F.supermodular_moment U V, U.dim_inf_add_sup V]
  have d : a.d U + a.d V ≤ₐ[G.res t.h.v] a.d (U ⊓ V) + a.d (U ⊔ V) := by
    rtrop only [a.super U V]
  unfold pressure
  trop only [d,e]

theorem pressure_order [W.Graded] (hc : 0 ≤ c) {u v : G.R} {U V : X.Sub}
    (hu : a.pressure F c u U = a.peak F c u)
    (hv : a.pressure F c v V = a.peak F c v) :
    (u-v)*U.leak V ≤ₐ[G.res t.h.v] (0 : G.R) := by
  have h := a.pressure_super F c v hc U V
  have j := a.pressure_le F c v (U ⊔ V)
  have i := a.pressure_le F c u (U ⊓ V)
  have e := a.pressure_shift F c u v (U ⊓ V)
  have d := a.pressure_shift F c u v U
  unfold Obj.Sub.leak
  rw [mul_sub]
  trop only [h,j,i,e,d,hu,hv]

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
