module

public import OAI.NumberTheory.Langlands.BUP.Gather
public import OAI.NumberTheory.Langlands.Hatch
public import OAI.NumberTheory.Langlands.ULPlan.Family
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Passing componentwise observations to bounded ultraproducts
-/

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter

namespace AF.Rafter

variable {C C' D : Ac} {q : AF C' C} {F G : AF C D}

public lemma span_nat (r : q.Rafter) (p : AT (q.seq F) (q.seq G)) {x y}
    (f : Mor (q x) (q y)) : F.map f ≫ₐ p.app y = p.app x ≫ₐ G.map f := by
  obtain ⟨z,h,k,l,e⟩ := r.span f
  have v : F.map _ ≫ₐ p.app x = p.app z ≫ₐ G.map _ := p.natural h
  apply (F.map_isIso l).cancel_left.mp
  rw [← Mor.seq_assoc, ← F.map_seq, ← Mor.seq_assoc (F.map (q.map h)), v,
    Mor.seq_assoc, ← G.map_seq, e]
  exact p.natural k

public lemma unpre (r : q.Rafter) (p : AT (q.seq F) (q.seq G)) :
    ∃ t : AT F G, ∀ x, t.app (q x) = p.app x := by
  choose X e' using r.ess
  let e (x) := (e' x).some
  let m (x) := F.map (e x).inv ≫ₐ p.app (X x) ≫ₐ G.map (e x).hom
  have back (x) : F.map (e x).hom ≫ₐ m x = p.app (X x) ≫ₐ G.map (e x).hom := by
    simp only [m, ← Mor.seq_assoc, ← F.map_seq]
    simp
  refine ⟨⟨m, ?_⟩, ?_⟩
  · intro x y f
    apply (F.map_isIso (e x).hom_isIso).cancel_left.mp
    rw [← Mor.seq_assoc _ (m x), back]
    unfold m
    rw [← Mor.seq_assoc (F.map f), ← F.map_seq, ← Mor.seq_assoc,
      ← F.map_seq, ← Mor.seq_assoc, r.span_nat p (_ ≫ₐ _ ≫ₐ _),
      Mor.seq_assoc, Mor.seq_assoc, ← G.map_seq, ← G.map_seq]
    simp
  · intro x
    apply (F.map_isIso (e _).hom_isIso).cancel_left.mp
    exact (back (q x)).trans (r.span_nat p _).symm

end AF.Rafter

namespace BUP

open DG _root_.CategoryTheory

variable {I : Type} {U : UFrame I}
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
variable {E : I → Ac.{0}} [∀ i, Abel (E i)] {P : ULPlan U E}
variable [Serre.Available.{0}]

variable {F G : ∀ i, AF (C i).triCat.ac (E i)}

public lemma Valid.gather (v : K.Valid) (k : ∀ i, (F i).Cohom)
    (ok : ∀ X : K.pre.Obj, P.ok (fun i => (F i).sample (X.val i)))
    (zero : ∀ X, Limits.IsZero (K.ob X) → IsZeroA (P.obj _ (ok X))) :
    ∃ f : K.Gather P F, f.get.Cohom := by
  have := v.pre_stable
  let B := P.into (fun i => ((K.eval i).exact.af.seq (F i))) ok
  have coh : B.Cohom := by
    intro x y z a b t
    exact P.map_exact (B.sample x) (B.sample y) (B.sample z)
      (Eventually.of_forall fun i => k i ((K.eval i).exact t))
  obtain ⟨G,g,⟨a⟩⟩ := v.verdier.toFractions.cohomDesc K.q.exact coh zero
  exact ⟨⟨G, ok, a.app, fun {X Y} f => a.natural (K.pre.triCat.packMor f)⟩, g⟩

section
variable [Stable K.pre]
private noncomputable abbrev Gather.base (f : K.Gather P F) :=
  P.into (fun i => (K.eval i).exact.af.seq (F i)) f.ok

private noncomputable def Gather.compare (f : K.Gather P F) :
    AI (K.q.exact.af.seq f.get) f.base :=
  ⟨f.app, fun k => f.natural k.untri⟩

omit [Stable K.pre] in
public lemma Valid.carries (v : K.Valid) (f : K.Gather P F) (g : K.Gather P G)
    (α : ∀ i, AT (F i) (G i)) :
    ∃ t, f.Carries g α t := by
  have := v.pre_stable
  let b : AT f.base g.base := ⟨fun _ => P.map _ _ (fun i => (α i).app _), by
    intro x y a
    erw [ULPlan.into_map, ULPlan.into_map, ← P.map_seq, ← P.map_seq]
    exact P.map_congr _ _ fun i => (α i).natural _⟩
  obtain ⟨t,h⟩ := (v.verdier.toFractions.hatch K.q.exact).toRafter.unpre
    ((f.compare.hom.seq b).seq g.compare.inv)
  refine ⟨t, fun X => ?_⟩
  apply (g.app X).inv_isIso.cancel_right.mp
  rw [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  exact h (K.pre.triCat.pack X)

end

namespace Gather

variable {D : I → Ac.{0}} [∀ i, Abel (D i)] {Q : ULPlan U D}
    {H : ∀ i, AF (E i) (D i)}

public noncomputable abbrev post (f : K.Gather P F)
    (h : P.PassFamily Q (fun i => i) H) : K.Gather Q (fun i => (F i).seq (H i)) where
  get := f.get.seq (P.sendFamily Q _ _ h)
  ok X := h.ok (P.repr (f.raw X))
  app X := (P.sendFamily Q _ _ h).iso (f.app X)
  natural {X Y} a := by
    let L := P.sendFamily Q _ _ h
    change L.map _ ≫ₐ L.map _ = L.map _ ≫ₐ _
    rw [← L.map_seq, f.natural, L.map_seq]
    exact congrArg (_ ≫ₐ ·) (P.sendFamily_map Q _ _ h _ _ _)

variable {f : K.Gather P F} {g : K.Gather P G}
    {α : ∀ i, AT (F i) (G i)} {t : AT f.get g.get}
    {Y : K.cat.triCat.ac} {X : K.pre.Obj}

@[expose] public noncomputable def onIso (f : K.Gather P F)
    (i : IsoA Y (K.cat.triCat.pack (K.ob X))) :
    IsoA (f.get Y) (f.raw X) :=
  (f.get.iso i).trans (f.app X)

public lemma Carries.onIso (h : f.Carries g α t) (i : IsoA Y (K.cat.triCat.pack (K.ob X))) :
    t.app Y ≫ₐ (g.onIso i).hom =
      (f.onIso i).hom ≫ₐ P.map _ (g.raw X) fun j => (α j).app _ := by
  change _ ≫ₐ g.get.map _ ≫ₐ _ = (f.get.map _ ≫ₐ _) ≫ₐ _
  rw [← Mor.seq_assoc, ← t.natural, Mor.seq_assoc, Mor.seq_assoc, h X]

public lemma onIso_post (h : P.PassFamily Q (fun i => i) H)
    (i : IsoA Y (K.cat.triCat.pack (K.ob X))) :
    ((f.post h).onIso i).hom =
      (P.sendFamily Q _ _ h).map (f.onIso i).hom :=
  ((P.sendFamily Q _ _ h).map_seq _ _).symm

end Gather
end BUP
end OAI.NumberTheory.Langlands
