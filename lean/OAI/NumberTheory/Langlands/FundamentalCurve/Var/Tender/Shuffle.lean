module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.FoldOps
public import OAI.NumberTheory.Langlands.ShapeBatch

/-!
# Crossing and degree transport
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y Z W : Clear U R}
  {a : Nozzle D X} {b : Nozzle D Y} {e : IsoA X Y}

lemma Fold.interchange (a : Nozzle D X) (b : Nozzle D Y)
    (c : Nozzle D Z) (d : Nozzle D W) :
    Fold ((a.tensor b).tensor (c.tensor d)) ((a.tensor c).tensor (b.tensor d))
      (tInterchange ..) :=
  (Fold.assoc ..).trans <|
    ((Fold.refl _).tensor ((Fold.assoc ..).symm.trans
      (((Fold.braid ..).tensor (.refl _)).trans (.assoc ..)))).trans (Fold.assoc ..).symm

private lemma tensor (f : Mor X Y) (g : Mor Z W) :
    (amber U R).map (f ⊗ₐ g) = (amber U R).map f ⊗ₐ (amber U R).map g := by
  simpa only [amber_mul, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid] using
    ((amber U R).mul_nat f g).symm

private lemma assoc (X Y Z : Clear U R) :
    (amber U R).map (tAssoc X Y Z).hom = (tAssoc (Dye X) (Dye Y) (Dye Z)).hom := by
  simpa only [amber_mul, IsoA.refl_hom, tMap_aid, Mor.aid_seq, Mor.seq_aid] using
    (amber U R).assoc X Y Z

private lemma braid (X Y : Clear U R) :
    (amber U R).map (tBraid X Y).hom = (tBraid (Dye X) (Dye Y)).hom := by
  simpa only [amber_mul, IsoA.refl_hom, Mor.aid_seq, Mor.seq_aid] using
    (amber U R).braid X Y

private lemma assoc_inv (X Y Z : Clear U R) :
    (amber U R).map (tAssoc X Y Z).inv = (tAssoc (Dye X) (Dye Y) (Dye Z)).inv :=
  congrArg IsoA.inv (show ((amber U R).toAF.iso (tAssoc X Y Z)) = tAssoc (Dye X) (Dye Y) (Dye Z) from
    IsoA.ext (assoc ..))

lemma amber_interchange (X Y Z W : Clear U R) :
    (amber U R).map (tInterchange X Y Z W).hom = (tInterchange (Dye X) (Dye Y) (Dye Z) (Dye W)).hom := by
  simp only [tInterchange, IsoA.trans_hom, IsoA.tensor, IsoA.refl_hom, IsoA.symm_hom,
    AF.map_seq, tensor, AF.map_aid, assoc, assoc_inv, braid]
  rfl

variable [NozzleAPI] [U.CI]

private lemma upper (h : Fold a b e) (ha : Hard a) (hb : Hard b) (s : Sb (Dye X)) :
    a.degree s ≤ b.degree (((amber U R).map e.hom).push s) := by
  obtain ⟨f,hf,hp⟩ := h.push
  obtain ⟨s,hs,rfl,g⟩ := ha.settles.recover s
  let u : Seeds Y := fun i => (R.nGen.map (f i).hom).push (s i)
  have w : wrap Y u = ((amber U R).map e.hom).push (wrap X s) := by
    rw [← hf, amber_map]
    exact (rawPlan U R).sub_push (Dye X) (Dye Y) (fun i => R.nGen.map (f i).hom) s
  rw [← w]
  refine hb.settles.score_le u ?_ ?_
  · filter_upwards [hp,hs] with i hi hj
    exact ((Mor.push_mono _ hj).trans_eq hi)
  · have h₁ := h.diff.mul (rank_wrap X s)
    rw [zero_mul] at h₁
    have h₂ := add_real g h₁
    rw [EReal.coe_zero, add_zero] at h₂
    refine h₂.congr fun i => ?_
    have hr : rk (u i) = rk (s i) :=
      (len _).sb_push_monic (R.exact_nGen.map_monic (f i).hom_monic) _
    have hd : (purse Y i).d (u i) = (purse X i).d (s i) :=
      Bundle.d_push _ _ (Bundle.satMono_of_isIso _ _ (R.nObj.map_isIso (f i).hom_isIso)) _
    rw [score_eq, score_eq, ← Degree.reward_shift, Degree.reward, Degree.reward,
      Bundle.degree_apply, Bundle.degree_apply, hd, hr]

lemma Fold.degree_eq (h : Fold a b e) (ha : Hard a) (hb : Hard b) (s : Sb (Dye X)) :
    b.degree (((amber U R).map e.hom).push s) = a.degree s := by
  refine le_antisymm ((upper h.symm hb ha _).trans_eq ?_) (upper h ha hb _)
  rw [← Mor.seq_push, ← AF.map_seq, IsoA.symm_hom, e.hom_inv, AF.map_aid, Mor.aid_push]

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
