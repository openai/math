/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Reserve
public import OAI.NumberTheory.RankCircuits.WFlags.Dye
public import OAI.NumberTheory.RankCircuits.Square.WC.Shrink

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  (a : W.Bundle X X') (b : W.Bundle Y Y')

variable {X₀ : HPrime → H.Obj}
  {a₀ : W.Bundle X X₀}
  {i : ∀ p, X₀ p ⟶ₕ X' p}
  {s : Scale}

lemma fee_mono [W.Sound] (hx : Legal X₀) (hi : Legal i) : Monotone (a.fee i) := by
  have : Legal X' := a.legal_hot
  intro u v uv
  unfold fee
  focus_sum +ae
  intro p hp
  exact Sub.leak_mono_left (a.red_mono (t.only hp) uv) _

namespace Shrink

open scoped HX.Sizes
variable [C.Compact] [W.Graded] {a} (h : a.Shrink a₀ i s)
include h

lemma bounded (u : X.Sub) :
    t.r.Mod (a₀.d u - a.d u : G.R) ∧ t.r.Mod (a.fee i u) := by
  have lo := a₀.grade a (Hom.id X) ⊤ u
  have hi := a₀.grade a (Hom.id X) u ⊥
  rw [Hom.id_stop,top_inf_eq,Hom.id_pass,top_sup_eq,d_top _ _,d_top _ _] at lo
  rw [Hom.id_stop,inf_bot_eq,Hom.id_pass,sup_bot_eq,d_bot _ _,d_bot _ _] at hi
  constructor
  · rtrop only [lo,hi,h.pole_zero]
  · rtrop only [h.volume,a.fee_mono a₀.legal_hot h.legal_i (show u ≤ ⊤ from le_top),
      a.fee_nonneg a₀.legal_hot h.legal_i u]

lemma error (u : X.Sub) {c : G.R} (pc : 0 < c) (lc : 1 ≼ₐ[G.res t.r.v] c) :
    |a₀.d u - (a.d u - a.fee i u)| ≤ₐ[G.res s.v] c*(a.cap - a.d u) := by
  by_cases j : t.r.Mod (a.d u)
  · rtrop only [h.degree j,pc,a.d_le_cap u,h.le]
  rtrop only [h.bounded u,j,pc,lc,a.d_le_cap u]

variable {F : X.Flag}

lemma line_eq {l u} (cost : t.r.Mod (a.dg F))
    (ml : s.Mod l) (mu : s.Mod u) (hf : F.Within l u) (e : l ≤ u)
    {Ml : G.Mod l} {Mu : G.Mod u} :
    lineInt l u (fun x => a₀.d (F.cut x)) Ml Mu =ₐ[G.res s.v]
      lineInt l u (fun x => a.d (F.cut x)) Ml Mu -
      lineInt l u (fun x => a.fee i (F.cut x)) Ml Mu := by
  have : Legal X' := a.legal_hot
  have : Legal X₀ := a₀.legal_hot
  have : Legal i := h.legal_i
  have gt := h.le
  refine spend_abs gt (by trop) (a.reserve F l u)
    (a.mod_reserve hf e cost (by trop) (by trop)) ?_
  intro c pc lc
  constructor <;> layer x <;> split
  · right; refine ⟨?_, by rtrop⟩
    trop only [h.error (F.cut x) pc lc]
  · left; simp
  · right; refine ⟨?_, by rtrop⟩
    trop only [h.error (F.cut x) pc lc]
  · left; simp

lemma dg_fee (hf : F.Fits s) (cost : t.r.Mod (a.dg F)) :
    a₀.dg F =ₐ[G.res s.v] a.dg F - F.lift (a.fee i) := by
  have : Legal X' := a.legal_hot
  have : Legal X₀ := a₀.legal_hot
  have : Legal i := h.legal_i
  have gt := h.le
  obtain ⟨u,p,m,w⟩ := hf.bound
  have e : -u ≤ u := by trop
  have line := h.line_eq (Ml := by trop) (Mu := by trop) cost m.neg m w e
  have bot : a.fee i ⊥ = 0 :=
    a.fee_vanish a₀.legal_hot h.legal_i _ (fun p hp => (a.red_bot (t.only hp)).le.trans bot_le)
  rw [←a₀.dg_window w e, ←a.dg_window w e,
    ←Flag.Within.window w e _ bot] at line
  have vol : G.res (-u)*a₀.vol =ₐ[G.res s.v]
      G.res (-u)*a.vol - G.res (-u)*a.fee i ⊤ := by
    rw [←mul_sub]
    let c := G.res (-u)
    have d : a₀.vol - (a.vol - a.fee i ⊤) ≺ₐ[G.res s.v] 1 := by rtrop only [gt,h.volume]
    have cm : c ≼ₐ[G.res s.v] 1 := by unfold c; rtrop only [gt,m]
    have z : c*a₀.vol - c*(a.vol - a.fee i ⊤) ≺ₐ[G.res s.v] 1 := by
      rw [←mul_sub]; trop only [d,cm]
    unfold c at z
    trop only [z]
  trop only [vol,line]

end Shrink

section
variable [C.Compact] [W.Graded]
open scoped HX.Sizes

lemma dg_move_mod {F : X.Flag} (u : X ≃ₕ Y) (hf : F.Fits t.r) (k : t.Speed)
    (p : t.r.Mod (a.pole b u.hom k)) :
    t.r.Mod (a.dg F k - b.dg (u.move F) k : G.R) := by
  obtain ⟨d,n,m,w⟩ := hf.bound
  have e : -d ≤ d := by trop
  have l := a.dg_move b u w e k
  have r := b.dg_move a u.symm (Flag.Within.move u w) e k
  have q := a.pole_inverse b u.hom u.symm.hom (by ext; simp) (by ext; simp) k
  simp at r
  rtrop

lemma Shrink.mod_dg {a} (h : Shrink a a₀ i s) {F} (hf : F.Fits t.r) :
    t.r.Mod (a₀.dg F) ↔ t.r.Mod (a.dg F) := by
  have d := a₀.dg_move_mod a (Iso.refl X) hf t.fast (by
    change t.r.Mod (a₀.pole a (Hom.id X))
    rtrop only [h.pole_zero])
  rw [Iso.move_refl] at d
  rtrop only [d]

end

/-- Hot wear domination for a fixed pair of subobjects follows if a
change of variables sends both the first reduction into the second
and the worn lattice image to itself. -/
lemma wear_le {u v : X.Sub} {p} (g : (X' p).Aut)
    (rigid : g.image (i p).range = (i p).range)
    (map : g.image (a.red p u) ≤ a.red p v) :
    a.wear i u p ≤ a.wear i v p := by
  rw [wear,←g.leak_image,rigid]
  exact Sub.leak_mono_left map _

lemma lift_fee_le [W.Sound] {a} (h : Shrink a a₀ i s)
    {F B : X.Flag} (δ : ℝˢ)
    (dom : ∀ p ∈ t.pays, ∀ x, a.wear i (B.cut x) p ≤ a.wear i (F.cut (x-δ)) p)
    (m : G.Mod δ := by score_mod) :
    B.lift (a.fee i) ≤ F.lift (a.fee i) + G.res δ * a.fee i ⊤ := by
  have : Legal X' := a.legal_hot
  have : Legal X₀ := a₀.legal_hot
  have : Legal i := h.legal_i
  have l : B.lift (a.fee i) ≤ (F.shift δ).lift (a.fee i) := by
    layer x
    rw [Flag.cut_shift]
    refine sub_le_sub ?_ le_rfl
    unfold fee
    focus_sum +ae
    intro p hp; exact dom p hp x
  rwa [F.lift_shift _ δ m,a.fee_vanish a₀.legal_hot h.legal_i ⊥
    (fun p hp => (a.red_bot (t.only hp)).le.trans bot_le),sub_zero] at l

/-- Transport at lower price on one flag across a shrinking.
The price uses the larger bundle, up to the wear-domination cost. -/
lemma Shrink.dg_transport [C.Compact] [W.Graded] {a} (h : Shrink a a₀ i s)
    {F : X.Flag} (u : X.Aut)
    {l r : ℝˢ} (hf : F.Within l r) (e : l ≤ r)
    (ml : s.Mod l) (mr : s.Mod r)
    (aff : t.r.Mod (a₀.dg F)) (pole : t.r.Mod (a.pole a u.hom))
    (δ : ℝˢ)
    (dom : ∀ p ∈ t.pays, ∀ x,
      a.wear i ((u.move F).cut x) p ≤ a.wear i (F.cut (x-δ)) p)
    (m : G.Mod δ := by score_mod) :
    a₀.dg F ≤ₐ[G.res s.v] a₀.dg (u.move F) +
      (G.res r - G.res l) * a.pole a u.hom + G.res δ * a.fee i ⊤ := by
  have le := h.le
  have fi := hf.fits ml mr
  have fi' := (hf.move u).fits ml mr
  have a1 := (h.mod_dg (fi.up le)).mp aff
  have a2 : t.r.Mod (a.dg (u.move F)) := by
    rtrop only [a1,a.dg_move_mod a u (fi.up le) t.fast pole]
  have hi := a.dg_auto u hf e
  have si : a.dg F ≤ₐ[G.res s.v] a.dg (u.move F) +
      (G.res r - G.res l) * a.pole a u.hom := by rtrop only [hi,le,t.gaps]
  trop only [si,h.dg_fee fi a1,h.dg_fee fi' a2,lift_fee_le h δ dom]

end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
