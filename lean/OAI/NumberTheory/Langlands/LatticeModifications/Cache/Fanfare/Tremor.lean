module

import OAI.NumberTheory.Langlands.DG.Control

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Flit
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.Loud
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-! # Propagation from a loud source -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

lemma Peals.iso {M : Type*} {Y : Type*} [Category* Y] {a b : Row M Y}
    (h : Peals a) (i : a ≅ b) : Peals b := by
  obtain ⟨s, c, e⟩ := h
  refine ⟨s, c, fun f g k => ?_⟩
  rw [← cancel_epi i.hom.tgt, ← cancel_mono i.inv.tgt]
  apply e
  intro m hm
  simp only [Category.assoc, Row.Hom.comm_assoc]
  rw [reassoc_of% (k m hm)]

variable {I : Type*} {d : Filter I}
  {M : Type} {Y : DGCat.{0}}

lemma Clear.iso [Stable Y] {a b a' b' : Row M Y.Obj} (h : Clear a b)
    (i : a ≅ a') (j : b ≅ b') : Clear a' b' :=
  ⟨h.1.of_iso (Row.srcIso i) (Row.srcIso j), h.2.of_iso (Row.tgtIso i) (Row.tgtIso j)⟩

variable {X R : DGCat.{0}} (p : Flit d X.Obj) (q : Flit d Y.Obj)
  {j : Enh R X} {a : Nick M X Y} {b : Nick M R Y}
  {v : R.Obj}

noncomputable def hit (i : a.pre j ≅ b) (v : R.Obj) :
    b.eval v ≅ a.eval (j.ob v) :=
  Nick.evalIso i.symm v ≪≫ eqToIso (a.eval_pre j v)

lemma tremor [CountableInterFilter d] {x : X.Obj} {y : Y.Obj}
    (i : a.pre j ≅ b) (l : j.ob v ≅ x) (r : b.src.ob v ≅ y)
    (h : Peals (b.eval v))
    (k : ∀ᶠ m in d, ∀ᶠ n in d, ∀ c, ∃ f : v ⟶ v,
      j.h.map f ≫ l.hom = l.hom ≫ p.ratio x m n c ∧
      b.src.h.map f ≫ r.hom = r.hom ≫ q.ratio y m n c) :
    a.Both (fun t => p.Rings q t.h (j.ob v)) := by
  suffices good : p.Rings q a.src.h (j.ob v) by
    obtain ⟨s, c, e⟩ := h.iso (hit i v)
    exact ⟨good, good.target (fun m => natH (a.cash m)) s c e⟩
  let e : a.src.comp j ≅ b.src := Row.srcIso i
  apply Flit.rings_iso p q (isoV e v ≪≫ r)
  filter_upwards [p.ratio_natural l.hom, k] with m g t
  filter_upwards [g, t] with n g t
  intro c
  obtain ⟨f, s, u⟩ := t c
  have eqn := (cancel_mono l.hom).mp ((g c).trans s.symm)
  erw [eqn, ← DGCat.Obj.comp_h_map]
  change _ ≫ atV e.hom v ≫ r.hom = (atV e.hom v ≫ r.hom) ≫ _
  erw [← Category.assoc, atV_nat, Category.assoc, u, Category.assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
