/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.PortLeak
public import OAI.NumberTheory.RankCircuits.HX.Iso
public import OAI.NumberTheory.RankCircuits.Square.WC.Budget

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

variable [C.Compact] [W.Graded] {σ : Scale}
    {a : W.Bundle X X'} {b : W.Bundle Y Y'}
    {f : X ⟶ₕ Y} {u : X.Aut} {c : ℝˢ}

omit [C.Compact] in
/-- On injective transport, reduction-image defect for any cut
is dominated by that for the whole space. -/
theorem Spec.refund_inj_image {p} {g}
    (s : a.Spec b p f g) (hf : f.Injective) (U : X.Sub) :
    a.refund b f U ⊥ p ≤ a.refund b f ⊤ ⊥ p := by
  rw [s.refund_eq_stop, s.refund_eq_stop]
  simp [Hom.stop, Hom.ker_eq_bot_iff.mpr hf]
  exact Sub.dim_mono (inf_le_inf_right _ (a.red_mono s.mem le_top))

namespace Budget

theorem inv_aut (h : a.Budget σ a u.hom c) : a.Budget σ a (u⁻¹).hom c := by
  have w := h.inverse (u⁻¹).hom (by ext; simp) (by ext; simp)
  simpa using w

theorem cost_aut (h : a.Budget σ a u.hom c) (U : X.Sub) :
    |(a.d (u.image U)).val - a.d U| ≤ₐ[σ.v] c := by
  have t := h.inv_aut.push_inj (u⁻¹).bijective.1 (u.image U)
  rw [Iso.inv_image_image] at t
  trop -triggers only [t,h.push_inj u.bijective.1 U]

theorem rebate_full (h : a.Budget σ b f c) (hf : f.Bijective) (hc : t.r.Mod c) :
    a.rebate b f ⊤ ⊥ ≤ₐ[σ.v] c + b.vol - a.vol := by
  have e := a.grade_rebate b f ⊤ ⊥ (by rw [d_top]; exact a.mod_vol)
    (by rw [d_bot]; rtrop) (h.afford hc)
  simp [Hom.stop,Hom.pass, Hom.ker_eq_bot_iff.mpr hf.1,
    Hom.range_eq_top_iff.mpr hf.2] at e
  rtrop -triggers only [e,h]

end Budget

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

namespace OAI.NumberTheory.RankCircuits.SQ.Correction.Carries

set_option synthInstance.maxSize 4096
open Growth NSA HX Tally
open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}


variable [C.Compact] [W.Graded] {σ : Scale}
    {a : W.Bundle X X'} {b : W.Bundle Y Y'}
    {P Q : q.Port H} {n : P.Sensor X'} {m : Q.Sensor Y'}
    {f : X ⟶ₕ Y} {g : P.Map Q} {c : ℝˢ}

/-- Readings transport up to the budget of an isomorphism. -/
theorem delta_image (r : Carries a n b m f g)
    (h : a.Budget σ b f c) (hf : f.Bijective) (hc : t.r.Mod c)
    (U : X.Sub) :
    (Q.read b m (f.image U)).delta ((Hom.block g).image (P.read a n U))
      ≤ₐ[σ.v] c + b.vol - a.vol := by
  have e : q.credit a b f U ⊥ ≤ q.credit a b f ⊤ ⊥ := by
    have : Legal X' := a.legal_hot
    have : Legal Y' := b.legal_hot
    unfold credit
    focus_sum
    intro i
    obtain ⟨_,s,_⟩ := r.compat i
    exact s.refund_inj_image hf.1 U
  rw [Sub.delta, Sub.leak_eq_zero.mpr (r.image U), add_zero]
  rtrop -triggers only [((r.leak_image U).trans e).trans (q.credit_le ..),
    h.rebate_full hf hc]

end OAI.NumberTheory.RankCircuits.SQ.Correction.Carries
