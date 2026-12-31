module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp
public import OAI.NumberTheory.Langlands.Cuts.TExact.TExactCoh
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Zee
import OAI.NumberTheory.Langlands.DG.Exact

/-! Calibration of the stamp on cohomology -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG

namespace Postage

section Extension

variable {A B C : Ac.{0}}

private def obs {F G : AF A C} (t v : AI F G) (a : A) : Prop :=
  (t.app a).hom = (v.app a).hom

private lemma obs_step {F G : AF A C} (t v : AI F G) {x y} {u : Mor x y}
    (h : (F.map u).IsIso) :
    obs t v x ↔ obs t v y := by
  have k : (G.map u).IsIso := by
    have p := h.seq (t.app y).hom_isIso
    rw [t.natural] at p
    exact p.of_seq_right (t.app x).hom_isIso
  unfold obs
  rw [← k.cancel_right,← t.natural,← v.natural,h.cancel_left]

variable (r : AF A B) (i : AF B A) (s : AI (AF.id B) (i.seq r))
variable {F G : AF B C}

private def restrict (t : AI (r.seq F) (r.seq G)) : AI F G :=
  (s.post F).trans ((t.pre i).trans (s.post G).symm)

private lemma obs_i (t : AI (r.seq F) (r.seq G)) (b) :
    obs t ((restrict r i s t).pre r) (i b) := by
  apply ((s.post F).app b).hom_isIso.cancel_left.mp
  have h := (restrict r i s t).natural (s.app b).hom
  refine Eq.trans ?_ h.symm
  simp [restrict,← AF.map_seq,G.map_aid]

private lemma extendsIso {H : Heart} {Y : Mint H} (h : Y.Tails) (V : AF H.C C)
    (K : AF Y.metal.heart C) (t : AI (Y.H0.seq V)
      ((Y.metal.price.coh (-1/2)).seq K)) :
    ∃ w : AI (Y.pay.seq V) K, t = w.pre (Y.metal.price.coh (-1/2)) := by
  refine ⟨restrict _ _ (Y.metal.price.heartCoh (-1/2)) t, AI.ext ?_⟩
  suffices ∀ v : AI (Y.H0.seq V) _, (∀ b, obs t v ((Y.metal.price.heartIncl (-1/2)) b)) →
      ∀ a, obs t v a from this _ (obs_i (F := Y.pay.seq V) _ _ (Y.metal.price.heartCoh (-1/2)) t)
  intro v q a
  let x := Y.metal.C.triCat.unpack a
  let x' := Y.metal.price.upper (-1/2) x
  let b := Y.metal.price.H (-1/2) x
  have hi := tails_inc h (Y.metal.price.cut_tri (-1/2) x) (Y.metal.price.lower_low _ _)
  have hj := tails_proj h (Y.metal.price.cut_tri (-1/2+1) x') (Y.metal.price.upper_high _ _)
  exact (obs_step t v (V.map_isIso hi)).mp ((obs_step t v (V.map_isIso hj)).mpr (q b))

end Extension

variable {H J : Heart} {Y : Mint H} {Z : Mint J} {V : AF H.C J.C}
variable (p : Postage Y Z V)

lemma send_t : Y.metal.price.TExact (-1/2) Z.metal.price.toCuts (-1/2) p.send.h := by
  have e : p.send.code.h ≅ p.send.h := DMap.hMk _ ≪≫ eqToIso p.send.agrees
  refine ⟨?_,fun x h => ⟨Z.metal.price.high_iso (p.showprice.high h.1) (e.app x),
    Z.metal.price.low_iso (p.showprice.low h.2) (e.app x)⟩⟩
  erw [← p.send.agrees]
  exact p.send.enh.exact

/-- `fee` on H⁰ is the canonical truncation comparison,
using an appropriate choice of identification on hearts. -/
lemma charges (h : Y.Tails) :
    ∃ w : AI (Y.pay.seq V) (p.send_t.heart.seq Z.pay),
      p.fee = (w.pre (Y.metal.price.coh (-1/2))).trans (p.send_t.coh.post Z.pay) := by
  let g := p.send_t.coh.post Z.pay
  obtain ⟨w,e⟩ := extendsIso h V (p.send_t.heart.seq Z.pay) (p.fee.trans g.symm)
  refine ⟨w,?_⟩
  erw [← e]
  exact AI.ext fun a => congrArg IsoA.hom (show p.fee.app a =
    ((p.fee.app a).trans (g.app a).symm).trans (g.app a) from
    (IsoA.trans_assoc .. |>.trans
      ((congrArg _ (IsoA.symm_trans_self (g.app a))).trans (IsoA.trans_refl _))).symm)

end Postage

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
