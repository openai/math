module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Gesso
public import OAI.NumberTheory.Langlands.ULPlan.Fun
public import OAI.NumberTheory.Langlands.AF.InRoll

/-! # The coefficient functor to a larger annual studio -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG Filter
open scoped Ac

namespace Easel

variable {I ι : Type} {G : Gesso I ι} (E : Easel G)

theorem ok_via (X : ∀ i, (G.H i).C) (h : G.plan.ok X) :
    E.larger.plan.ok (fun i => E.via i (X i)) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b, hb.mono fun i hi => ?_⟩
  exact ((AF.scales_one_iff.mp (E.scales i)).2 _).le.trans hi

theorem bounded (h : G.Bounded) : E.larger.Bounded :=
  fun _ _ l => E.ok_via _ (h l)

theorem passes :
    G.plan.Pass E.larger.plan (fun i => (G.plan.eval i).seq (E.via i)) where
  ok X := E.ok_via _ (G.plan.ok_eval X)
  exact := Eventually.of_forall fun i =>
    (G.plan.eval_exact i).seq (AF.scales_one_iff.mp (E.scales i)).1
  mass X := by
    refine tendsto_nhds_unique (E.larger.plan.tendsto_mass _) ?_
    refine (G.plan.tendsto_seqLength X).congr' (Eventually.of_forall ?_)
    intro i
    change ENNReal.ofReal (len _ (G.plan.eval i X)) =
      ENNReal.ofReal (len _ (E.via i (G.plan.eval i X)))
    exact congrArg ENNReal.ofReal ((AF.scales_one_iff.mp (E.scales i)).2 _).symm

variable [Serre.Available.{0}]

@[implicit_reducible]
def ink : AF G.heart.C E.larger.heart.C :=
  G.plan.send _ _ E.passes

theorem ink_scales : E.ink.Scales 1 :=
  G.plan.send_scales _ _ E.passes

variable {X Y : ∀ i, (G.H i).C}

abbrev up (X : ∀ i, (G.H i).C) (i : I) := E.via i (X i)

def tint (x : G.plan.ok X) :
    IsoA (E.ink (G.plan.totalObj X)) (E.larger.plan.totalObj (E.up X)) :=
  (E.ink.iso (G.plan.totalIso X x)).trans
    (E.larger.plan.totalIso _ (E.ok_via X x)).symm

theorem tint_hom (x : G.plan.ok X) :
    (E.tint x).hom ≫ₐ (E.larger.plan.totalIso _ (E.ok_via X x)).hom =
      E.ink.map (G.plan.totalIso _ x).hom := by
  change (E.ink.map (G.plan.totalIso _ x).hom ≫ₐ
    (E.larger.plan.totalIso _ (E.ok_via X x)).inv) ≫ₐ _ = _
  rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem ink_tint (x : G.plan.ok X) (y : G.plan.ok Y)
    (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (E.up X i) (E.up Y i))
    (h : ∀ᶠ i in G.U.f, g i = (E.via i).map (f i)) :
    E.ink.map (G.plan.totalMap X Y f) ≫ₐ (E.tint y).hom =
      (E.tint x).hom ≫ₐ E.larger.plan.totalMap _ _ g := by
  let Q := E.larger.plan
  have a : E.ink.map (G.plan.map (G.plan.obj _ x) (G.plan.obj _ y) f) =
      Q.map (Q.obj _ (E.ok_via X x)) (Q.obj _ (E.ok_via Y y)) g :=
    (G.plan.send_map _ _ E.passes _ _ _).trans (Q.map_congr_ae _ _ h).symm
  apply (E.larger.plan.totalIso _ (E.ok_via Y y)).hom_monic.cancel.mp
  rw [Mor.seq_assoc, E.tint_hom, ← E.ink.map_seq, G.plan.totalMap_hom _ _ x,
    E.ink.map_seq, a, Mor.seq_assoc (E.tint _).hom,
    E.larger.plan.totalMap_hom _ _ (E.ok_via X x), ← Mor.seq_assoc, E.tint_hom]

/-- Agreement on all old edges. -/
def matchesOld (h : G.Bounded) (w : E.Works) :
    (G.studio.roll.post E.ink.inRoll).Match (E.larger.studio.roll.pre E.enter) where
  live a := a
  iso _ _ a :=
    let t := E.tint (h a)
    ⟨t.hom, t.inv, t.hom_inv, t.inv_hom⟩
  test x _ _ f a b :=
    E.ink_tint (h a) (h b) (G.map x f) (E.larger.map x f)
      (Eventually.of_forall fun _ => rfl)
  edge e p a b :=
    E.ink_tint (h a) (h b) _ _ (w.old e p a b)

private theorem total_square {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
    (P : ULPlan U C) {A B C₀ D} (a : P.ok A) (b : P.ok B) (c : P.ok C₀) (d : P.ok D)
    {f : ∀ i, Mor (A i) (B i)} {g : ∀ i, Mor (B i) (D i)}
    {k : ∀ i, Mor (A i) (C₀ i)} {l : ∀ i, Mor (C₀ i) (D i)}
    (h : ∀ᶠ i in U.f, f i ≫ₐ g i = k i ≫ₐ l i) :
    P.totalMap _ _ f ≫ₐ P.totalMap _ _ g = P.totalMap _ _ k ≫ₐ P.totalMap _ _ l := by
  apply (P.totalIso _ d).hom_monic.cancel.mp
  rw [Mor.seq_assoc, Mor.seq_assoc, P.totalMap_hom _ _ b, P.totalMap_hom _ _ c,
    ← Mor.seq_assoc, P.totalMap_hom _ _ a, ← Mor.seq_assoc (P.totalMap _ _ k),
    P.totalMap_hom _ _ a, Mor.seq_assoc, Mor.seq_assoc,
    ← P.map_seq, ← P.map_seq, P.map_congr_ae _ _ h]

/-- Natural on all edges (new or old). -/
theorem natural (h : G.Bounded) (w : E.Works) : E.larger.studio.roll.Natural :=
  fun e _ _ f a b c d =>
    total_square _ (E.bounded h a) (E.bounded h b) (E.bounded h c) (E.bounded h d)
      (w.square e f a b c d)

end Easel

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
