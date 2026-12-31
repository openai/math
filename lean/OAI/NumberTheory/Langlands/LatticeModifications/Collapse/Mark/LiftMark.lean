module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
import OAI.NumberTheory.Langlands.BUP.Eventually
import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Lifting marks to a bounded ultraproduct
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse
open CategoryTheory DG _root_.Filter Lab


namespace Mark
variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable (K : BUP U C) (n : ∀ i, Mark (C i))

/-- Stronger tracing: an actual mark in bulk, realizing both component
and quotient marks. -/
def Bridge (m : Mark K.cat) : Prop :=
  ∃ p : Mark K.pre, (∀ i, p.Backs (n i) (K.eval i).h) ∧ p.Backs m K.q.h

variable {K n}

theorem Bridge.trace {m} (b : Bridge K n m) : Trace K n m := by
  obtain ⟨p,s,q⟩ := b
  exact fun x => ⟨_,p.arrow x,q x,.of_forall (fun i => s i x)⟩

private theorem at_eq {D : DGCat.{0}} {S : Shape} {f g : Diag S D}
    (e : f = g) (x) :
    atV (eqToHom e) x = eqToHom (by rw [e]) := by
  cases e
  exact atV_id _ _


private def vertI {D : DGCat.{0}} {S : Shape} {f g : Diag S D}
    (j : f ≅ g) (x) : f.ob x ≅ g.ob x where
  hom := atV j.hom x
  inv := atV j.inv x
  hom_inv_id := atV_hom_inv_id j x
  inv_hom_id := atV_inv_hom_id j x

omit [∀ i, Stable (C i)] in
private theorem pack (F : Enh K.pre K.pre)
    (h : ∀ i, DMap.mk F ≫ K.small i = K.small i ≫ DMap.mk (n i).T) :
    ∃ s : K.pre.eta ⟶ F, ∀ i, Backs ⟨F, s⟩ (n i) (K.eval i).h := by
  simp only [BUP.small, Strict.arr, ← DMap.mk_comp, Strict.enh_comp, DMap.mk_eq] at h
  let j (i) := (h i).some
  obtain ⟨s,H⟩ := K.hom_exists (f:=K.pre.eta) (g:=F) (fun i =>
    eqToHom (show ((K.eval i).post _).obj K.pre.eta =
        (C i).eta.comp (K.eval i).enh by
      rw [DGCat.Obj.eta_comp, ← Strict.enh_comp, DGCat.Obj.comp_eta]) ≫
      ((K.eval i).enh.pre _).h.map (n i).s ≫ (j i).inv)
  refine ⟨s, fun i x => ⟨vertI (j i) x,?_⟩⟩
  have e := H i
  have b := congrArg (fun f => atV f x) e
  rw [atV_post, atV_comp, at_eq, atV_comp, atV_pre] at b
  exact (Iso.comp_inv_eq (vertI (j i) x).symm).mpr (b.trans (Category.id_comp _))

private theorem descend (v : K.Valid) (p : Mark K.pre) (G : Enh K.cat K.cat)
    (h : K.promote ≫ DMap.mk G = DMap.mk p.T ≫ K.promote) :
    ∃ s : K.cat.eta ⟶ G, p.Backs ⟨G, s⟩ K.q.h := by
  rw [BUP.promote, ← DMap.mk_comp, ← DMap.mk_comp, DMap.mk_eq] at h
  let j := h.some
  let := v.verdier.full K.cat
  obtain ⟨s,e⟩ := (K.q.pre K.cat).h.map_surjective (X:=K.cat.eta) (Y:=G)
    (eqToHom (show K.cat.eta.comp K.q = K.q.comp K.pre.eta by
      rw [DGCat.Obj.eta_comp, DGCat.Obj.comp_eta]) ≫
      (K.q.post K.pre.bar).h.map p.s ≫ j.inv)
  refine ⟨s, fun x => ⟨vertI j.symm x,?_⟩⟩
  have b := congrArg (fun f => atV f x) e
  rw [atV_pre, atV_comp, at_eq, atV_comp, atV_post_enh] at b
  exact (b.trans (Category.id_comp _)).symm

theorem via_bridge (v : K.Valid) (G : Enh K.cat K.cat)
    (a : K.Via K id (fun i => DMap.mk (n i).T) (DMap.mk G)) :
    ∃ s : K.cat.eta ⟶ G, Bridge K n ⟨G, s⟩ := by
  obtain ⟨f,a,e⟩ := a
  induction f using DMap.ind with | _ F =>
  obtain ⟨s,r⟩ := pack (n:=n) F a
  obtain ⟨t,q⟩ := descend v ⟨F,s⟩ G e.symm
  exact ⟨t, ⟨F,s⟩, r, q⟩

theorem exists_bridge (v : K.Valid)
    (adm : K.Admits K id (fun i => DMap.mk (n i).T)) :
    ∃ m, Bridge K n m := by
  have a := adm.via v v
  rw [← DMap.mk_rep (K.send ..)] at a
  obtain ⟨_,h⟩ := via_bridge v _ a
  exact ⟨_,h⟩

/-- Total choice of bounded-ultraproduct mark. -/
def lift (K : BUP U C) (n : ∀ i, Mark (C i)) : Mark K.cat :=
  @Classical.epsilon _ ⟨⟨_,𝟙 _⟩⟩ (Bridge K n)

theorem lift_bridge (v : K.Valid) (adm : K.Admits K id (fun i => DMap.mk (n i).T)) :
    Bridge K n (lift K n) :=
  Classical.epsilon_spec (exists_bridge v adm)

variable {m : Mark K.cat}

theorem Trace.iso (t : Trace K n m) (v : K.Valid) (thin : K.Thin)
    (x : K.pre.Obj) (h : ∀ᶠ i in U.f, IsIso ((n i).arrow (x.1 i))) :
    IsIso (m.arrow (K.ob x)) := by
  obtain ⟨y,f,⟨i,e⟩,a⟩ := t x
  rw [← e]
  have : IsIso (K.q.h.map f) := v.iso_of_eventual thin f (by
    filter_upwards [a,h] with i ⟨j,b⟩ r
    rw [← Iso.comp_inv_eq j |>.mpr b.symm]
    exact inferInstanceAs (IsIso ((n i).arrow (x.1 i) ≫ j.inv)))
  infer_instance

variable {ι : Type} {L : Lab ι} {B : Catalog U L}
variable {P : Press B.C} {d : ℕ} {v : ι → ℝ} {n : ∀ i, Mark (B.C i)}

theorem Runs.trace [BookLaw] [Price.InitialAPI]
    (r : Runs B n v) (s : B.InPrint d P) :
    Trace (B.K P) n (lift (B.K P) n) :=
  (lift_bridge s.valid (r.admits s)).trace

end Mark
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
