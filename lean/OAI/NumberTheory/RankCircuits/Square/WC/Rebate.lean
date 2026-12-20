/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Clip
public import OAI.NumberTheory.RankCircuits.Square.WC.Spec

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable (a b) (f : X ⟶ₕ Y)

/-- Local deficit between reduced image-side cut and image generated
using the reduced graph over `U`. -/
def refund (U : X.Sub) (V : Y.Sub) (p : HPrime) : G.R :=
  (b.red p (f.pass U V)).leak
    ((Hom.snd ..).pass ((a ×ᵥ b).red p (f.graphOver U)) (b.red p V))

/-- Aggregate of local deficits over paying primes. -/
def rebate (U : X.Sub) (V : Y.Sub) : G.R :=
  Scale.sumOn t.pays (a.refund b f U V)

@[legal] theorem legal_refund : Legal (@refund G _ C _ H t W) := by unfold refund; legal
@[legal] theorem legal_rebate : Legal (@rebate G _ C _ H t W) := by unfold rebate; legal

theorem legal_refund_p (U : X.Sub) (V : Y.Sub) : Legal (a.refund b f U V) := by
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  legal

theorem refund_nonneg (U : X.Sub) (V : Y.Sub) (p : HPrime) :
    0 ≤ a.refund b f U V p := Sub.leak_nonneg ..

theorem rebate_nonneg (U : X.Sub) (V : Y.Sub) : 0 ≤ a.rebate b f U V :=
  Scale.sumOn_nonneg t.pays (f:=a.refund b f U V) (a.legal_refund_p b f U V) (fun p _ => a.refund_nonneg b f U V p)

theorem refund_le (U : X.Sub) (V : Y.Sub) (hp : p ∈ t.pays) :
    a.refund b f U V p ≤ a.rebate b f U V :=
  Scale.single_le_sumOn _ (a.legal_refund_p b f U V) (fun _ _ => refund_nonneg ..) hp

variable {a b f} [W.Sound]

namespace Spec

variable {f' : X' p ⟶ₕ Y' p} (hf : a.Spec b p f f')
include hf

theorem pass_le (U : X.Sub) (V : Y.Sub) :
    f'.pass (a.red p U) (b.red p V) ≤ b.red p (f.pass U V) :=
  sup_le (hf.red_maps le_sup_left) (red_mono _ hf.mem le_sup_right)

theorem le_stop (U : X.Sub) (V : Y.Sub) :
    a.red p (f.stop U V) ≤ f'.stop (a.red p U) (b.red p V) :=
  le_inf (red_mono _ hf.mem inf_le_left)
    (Hom.image_le.mp (hf.red_maps (f.image_stop U V)))

theorem refund_eq (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p =
      (b.red p (f.pass U V)).leak (f'.pass (a.red p U) (b.red p V)) := by
  simp [refund,hf.graphOver,Hom.pass]

theorem refund_eq_pass (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = (b.red p (f.pass U V)).dim -
      (f'.pass (a.red p U) (b.red p V)).dim := by
  rw [hf.refund_eq,Sub.leak,inf_of_le_right (hf.pass_le U V)]

theorem refund_eq_stop (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = (f'.stop (a.red p U) (b.red p V)).dim -
      (a.red p (f.stop U V)).dim := by
  have e := f'.dim_stop_pass (a.red p U) (b.red p V)
  rw [a.dim_red hf.mem,b.dim_red hf.mem] at e
  rw [hf.refund_eq_pass,a.dim_red hf.mem,b.dim_red hf.mem]
  cash [f.dim_stop_pass U V]

theorem refund_eq_bar (U : X.Sub) (V : Y.Sub) :
    a.refund b f U V p = G.res t.bar * (f.image U).leak V -
      (f'.image (a.red p U)).leak (b.red p V) := by
  rw [hf.refund_eq_pass,b.dim_red hf.mem,Sub.leak_eq,Sub.leak_eq,b.dim_red hf.mem]
  unfold Hom.pass
  ring

theorem refund_lip (U U' : X.Sub) (V V' : Y.Sub) :
    a.refund b f U V p - a.refund b f U' V' p ≤
      G.res t.bar * (U.delta U' + V.delta V') := by
  rw [hf.refund_eq_pass,hf.refund_eq_pass,b.dim_red hf.mem,b.dim_red hf.mem]
  have e : (f.pass U V).dim - (f.pass U' V').dim ≤ U.leak U' + V.leak V' := by
    cash [(f.pass U V).dim_le_add_leak (f.pass U' V'), f.leak_stop_pass U U' V V']
  have e' : (f'.pass (a.red p U') (b.red p V')).dim - (f'.pass (a.red p U) (b.red p V)).dim ≤
      G.res t.bar * (U'.leak U + V'.leak V) := by
    cash only [(f'.pass (a.red p U') (b.red p V')).dim_le_add_leak (f'.pass (a.red p U) (b.red p V)),
      f'.leak_stop_pass (a.red p U') (a.red p U) (b.red p V') (b.red p V),
      a.red_leak hf.mem U' U, b.red_leak hf.mem V' V]
  have h : 0 ≤ G.res t.bar := by rtrop
  cash unfold [Sub.delta]

end Spec

theorem Arrow.rebate_lip {f'} (hf : a.Arrow b f f')
    (U U' : X.Sub) (V V' : Y.Sub) :
    a.rebate b f U V - a.rebate b f U' V' ≤
      G.res (HFinset.card t.pays) * (G.res t.bar * (U.delta U' + V.delta V')) := by
  rw [← Scale.sumOn_const (G:=G) t.pays, rebate, rebate,
    ← Scale.sumOn_sub _ (a.legal_refund_p b f U V) (a.legal_refund_p b f U' V')]
  have ha : Legal X' := a.legal_hot
  have hb : Legal Y' := b.legal_hot
  refine Scale.sumOn_mono t.pays ?_ ?_ ?_
  · legal
  · legal
  · exact (fun _ hp => (hf.spec (t.only hp)).refund_lip U U' V V')

theorem rebate_graphOver (a : W.Bundle X X') (b : W.Bundle Y Y') (f : X ⟶ₕ Y)
    (U : X.Sub) (V : Y.Sub) :
    (a ×ᵥ b).rebate b (Hom.snd ..) (f.graphOver U) V = a.rebate b f U V := by
  unfold rebate
  refine Scale.sumOn_congr t.pays ((a ×ᵥ b).legal_refund_p b _ _ _) (a.legal_refund_p b _ _ _) ?_
  intro p hp
  rw [(a.spec_snd b (t.only hp)).refund_eq,refund]
  simp [Hom.pass]

theorem mod_rebate (a : W.Bundle X X') (b : W.Bundle Y Y') (f : X ⟶ₕ Y)
    (U : X.Sub) (V : Y.Sub) : t.r.Mod (a.rebate b f U V) := by
  have h : a.rebate b f U V ≤ G.res (HFinset.card t.pays) * (G.res t.bar * Y.dim) := by
    rw [← Scale.sumOn_const (G:=G) t.pays, rebate]
    refine Scale.sumOn_mono t.pays (a.legal_refund_p b _ _ _) ?_ ?_
    · legal
    · intro p hp
      rw [← b.dim_hot (t.only hp),refund]
      cash
  rtrop [a.rebate_nonneg b f U V, b.mod_dim, t.r.light_mod t.pays]
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
