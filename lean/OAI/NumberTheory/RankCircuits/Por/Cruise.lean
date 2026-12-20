/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Vertical
public import OAI.NumberTheory.RankCircuits.Por.Duct
public import OAI.NumberTheory.RankCircuits.Por.Slope
public import OAI.NumberTheory.RankCircuits.Por.Brake

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

/-- Coherent motion budget at this stage. -/
structure Cruise (C : ℝ) : Prop where
  nn : 0 ≤ C
  pulse : F.Pulse
  cold {i a x} : r.Tag ε i a → x ≼ 1 →
    ((S.wave a x).nd (S.cold a))^2 ≤ₐ[2] z.main.G.ofReal ((C * sts x)^2)

namespace Cruise
variable {S} {C : ℝ} (q : S.Cruise C)
  {x : ℝˢ} (l : x ≼ 1)

include q

lemma bar_raw (ha : r.Tag ε i a) (H : Size h ε) :
    (S.bar ha H).speed (Token.tap i x l) ≤ₐ[2] z.main.G.ofReal ((C * sts x)^2) :=
  (AlmostLE.of_le (S.bar_speed ha H l)).trans (q.cold ha l)

lemma bar_fin (ha : r.Tag ε i a) (H : Size h ε) :
    (S.bar ha H).Finite (Token.tap i x l) := by
  unfold Body.Finite
  trop [q.bar_raw l ha H,(S.bar ha H).speed_nn (Token.tap i x l)]

lemma bar_pace (ha : r.Tag ε i a) (H : Size h ε) :
    (S.bar ha H).pace (Token.tap i x l) ≤ (C * sts x)^2 :=
  ((q.bar_fin l ha H).st.le (by trop)).mpr (q.bar_raw l ha H)


lemma rect_fin (i : ℤ) (W : Size w ε) (H : Size h ε) :
    (S.rect W H).Finite (Token.tap i x l) := by
  obtain ⟨a,ha,f,_⟩ := S.fitting W H i
  obtain ⟨_,u⟩ := S.hatch W H ha f
  exact u.finite (q.bar_fin l ha H)

def width (q : S.Cruise C) {x : ℝˢ} (l : x ≼ 1) (i : ℤ) (H : Size h ε) : Slope ε where
  pos := S.e.1
  f W := (S.rect W H).pace (Token.tap i x l)
  nn W := (q.rect_fin l i W H).nn
  add X Y := by
    have k := (S.vertical (X.plus Y) H X Y rfl).fuel (q.rect_fin l i (X.plus Y) H)
    simp only [Body.fuel,S.rect_mass] at k
    apply le_of_mul_le_mul_right _ (H.span_pos S.e.1)
    linarith

lemma rect_pace (i : ℤ) (W : Size w ε) (H : Size h ε) :
    (S.rect W H).pace (Token.tap i x l) ≤ (C * sts x)^2 := by
  let v := h * (r.b * r.p.num^i)
  have V : Size v ε := by unfold v; trop [S.zone,r.power i]
  refine (q.width l i H).slope_bound (D := span ε v * (C * sts x)^2) ?_ W
  intro y Y
  obtain ⟨a,ha,f,e⟩ := S.fitting Y H i
  obtain ⟨_,u⟩ := S.hatch Y H ha f
  have p := (u.fuel (q.bar_fin l ha H)).trans (mul_le_mul_of_nonneg_left
    (q.bar_pace l ha H) (S.bar ha H).mass_pos.le)


  rw [ha.2.1] at e
  change y + v = _ at e
  rw [Body.fuel,S.rect_mass,S.bar_mass,← e,Y.span_add V] at p
  change span ε y * (S.rect Y H).pace _ ≤ _
  apply le_of_mul_le_mul_right _ (H.span_pos S.e.1)
  linarith


lemma beats (W : Size w ε) (H : Size h ε) :
    F.Beats (S.rectM W H).deck S.unit (S.rect W H).base C (r.θ z) := by
  refine q.pulse _ _ (fun i => by trop [S.unit_size i,S.e]) S.unit_step _ (S.rooted W H)
    C q.nn ?_
  intro i x l
  let d := ((S.rect W H).run (Token.tap i x l)).nd (S.rect W H).base
  have sq : HasSt (d^2) _ := (q.rect_fin l i W H).st
  have st := has_sts (show d ≼ 1 by trop only [sq])
  have b : sts d ≤ C * |sts x| := by
    apply le_of_sq_le_sq _ (mul_nonneg q.nn (abs_nonneg _))
    rw [(st.pow 2).unique sq,mul_pow,sq_abs,← mul_pow]
    exact q.rect_pace l i W H
  have sx : HasSt (z.main.G.res x) (sts x) := by rtrop only [l,has_sts l]
  exact (st.le ((show HasSt (z.main.G.ofReal C) C by trop).mul sx.abs)).mp b
