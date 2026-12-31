module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Frame

/-! Transport of leases along row isomorphisms. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Trolley h M}

lemma earns_back
    {r : Recipe U (x.lamp m) M} {Ω : M}
    {R R' : Row M (venue x U F m).C.Obj} {v a p ℓ b f}
    (z : Earns x U m F r Ω R' v a p ℓ b f) (e : R ≅ R') :
    Earns x U m F r Ω R v (e.hom.src ≫ a) p ℓ b f := by
  obtain ⟨l, hl⟩ := z
  refine ⟨l, fun D g t => ?_⟩
  obtain ⟨i, hi⟩ := hl D g t
  refine ⟨Row.mapIso e _ ≪≫ i, ?_⟩
  rw [Iso.trans_hom, Row.comp_src, hi, Functor.map_comp, Category.assoc]
  rfl

variable {q : Tint t} {v w : h.seed} {a b : Gilt t}

def backX {r s} (j : LX q v s) (k : r ≅ s) : LX q v r :=
  ⟨j.here, Row.srcIso k ≪≫ j.iso, fun p hp => earns_back (j.earns p hp) k⟩

def backY {r s} (j : LY a s) (k : r ≅ s) : LY a r :=
  ⟨j.here, Row.srcIso k ≪≫ j.iso, fun y hy => earns_back (j.earns y hy) k⟩

lemma MovedX.back {e : h.Edge v w} {r s} {i : LX q v r} {j : LX q w s} {u}
    (d : MovedX i j e u) {r' s'} {k : r' ≅ r} {l : s' ≅ s} {u'}
    (h : u' ≫ l.hom.src = k.hom.src ≫ u) : MovedX (backX i k) (backX j l) e u' := by
  obtain ⟨m,hm,hj⟩ := d
  refine ⟨m, hm, ?_⟩
  change u' ≫ l.hom.src ≫ j.iso.hom = (k.hom.src ≫ i.iso.hom) ≫ _
  erw [← Category.assoc, h, Category.assoc, hj, Category.assoc]
  rfl

lemma MovedY.back {g : Shift a b} {r s} {i : LY a r} {j : LY b s} {u}
    (d : MovedY i j g u) {r' s'} {k : r' ≅ r} {l : s' ≅ s} {u'}
    (h : u' ≫ l.hom.src = k.hom.src ≫ u) : MovedY (backY i k) (backY j l) g u' := by
  obtain ⟨m,hm,hj⟩ := d
  refine ⟨m, hm, ?_⟩
  change u' ≫ l.hom.src ≫ j.iso.hom = (k.hom.src ≫ i.iso.hom) ≫ _
  erw [← Category.assoc, h, Category.assoc, hj, Category.assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
