/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.LensProjection
public import OAI.NumberTheory.RankCircuits.Lens.Projection
public import OAI.NumberTheory.RankCircuits.Lens.Quote

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
variable {z : Station} {g : Scale} {s t L : Slot} {p : HPrime} {k : ℕˢ}

private theorem low_bracket (h : z.Pairing s t p k) (gd : g ≤ z.d) (rd : HitReads s t g)
    (m M price : z.G.R)
    (l : z.G.res (hitDepth' s t p) * m ≤ price)
    (u : price ≤ z.G.res (hitDepth s t p) * M) :
    s.ShareBracket g m.val M.val (s.t/t.t) (price.val / (t.t * p.log / (p.num ^ k))) := by
  have nz : p.num ^ k ≠ 0 := (h.align.pos).ne'
  let K := t.t * p.log / (p.num ^ k)
  have a : 1 + s.t/t.t = s.a/K * hitDepth s t p := by
    unfold K hitDepth
    rw [h.left]
    field_simp [nz,s.a_pos.ne',p.log_pos.ne',t.t_pos.ne']
  have b : 1 - s.t/t.t = s.b/K * hitDepth' s t p := by
    unfold K hitDepth'
    rw [h.right]
    field_simp [nz,s.b_pos.ne',p.log_pos.ne',t.t_pos.ne']
  have md : z.G.Mod (hitDepth s t p) ∧ z.G.Mod (hitDepth' s t p) ∧
      0 < K ∧ z.G.Mod (s.a/K) ∧ z.G.Mod (s.b/K) := by
    have inv : g.Mod t.t⁻¹ := rd.2.2.2.1
    have pm : z.d.Mod (p.num ^ k) := by trop only [h.low,h.high,h.left]
    unfold K; refine ⟨?_,?_,?_,?_,?_⟩
    · trop only [h.depth_mod]
    · trop only [h.has,h.low,h.high]
    · trop only [h.align.pos]
    all_goals trop only [gd,inv,pm,h.low,s.b_le]
  obtain ⟨du,dl,k0,ma,mb⟩ := md
  have lm : hitDepth' s t p * m.val ≤ₐ[z.G.v] price.val :=
    ((Scale.res_approx dl).mul_right m.mod).le.trans (AlmostLE.of_le l)
  have um : price.val ≤ₐ[z.G.v] hitDepth s t p * M.val :=
    AlmostLE.trans (AlmostLE.of_le u) (((Scale.res_approx du).mul_right M.mod).symm.le)
  have drop {x y : ℝˢ} (_e : x ≤ₐ[z.G.v] y) : x ≤ₐ[g.v] y := by trop only [gd,_e]
  have rearrange (x : ℝˢ) : x * (price.val / K) = x/K * price.val := by ring
  refine ⟨by trop only, ?_, ?_⟩
  · rw [b,mul_assoc,rearrange]
    exact drop (lm.mul_left_nonneg (div_nonneg s.b_pos.le k0.le) mb)
  · rw [a,mul_assoc,rearrange]
    exact drop (um.mul_left_nonneg (div_nonneg s.a_pos.le k0.le) ma)

namespace LowProjection
variable {X : z.C.Obj} {Y Z : z.H.Obj}
variable {E : RadialView Y} {q : Y ⟶ₕ Z} {P : RadialView X} {R : X.Sub → Y.Sub}
variable (a : z.LowProjection s t p k E q)
include a

theorem depth_nonneg : 0 ≤ z.G.res (hitDepth s t p) := by
  rtrop only [a.pairing.depth_mod]

theorem lip (r : BarModel z.B R) (U V : X.Sub) :
    (q.image (R U)).leak (q.image (R V)) ≤ z.G.res (hitDepth s t p) * U.leak V :=
  r.leak_image a.upper a.depth_nonneg U V

variable (r : RadialModel z.B R L P E)
include r

theorem upper_dim (U : X.Sub) :
    (q.image (R U)).dim ≤ z.G.res (hitDepth s t p) * (P.spread s U).dim :=
  (r.project_upper a.slice a.upper U).trans (r.leak_le le_rfl a.depth_nonneg _)

theorem lower_dim (U : X.Sub) :
    z.G.res (hitDepth' s t p) * (P.hard s U).dim ≤ (q.image (R U)).dim :=
  (r.le_leak le_rfl (by rtrop only [a.pairing.has,a.pairing.low,a.pairing.high]) _).trans
    (r.project_lower a.lower U)

theorem quote (gd : g ≤ z.d) (rd : HitReads s t g) (U : X.Sub) :
    P.LowQuote g s t p k U (q.image (R U)).dim.val :=
  low_bracket a.pairing gd rd _ _ _ (a.lower_dim r U) (a.upper_dim r U)

end LowProjection
end Station
end OAI.NumberTheory.RankCircuits.Square
