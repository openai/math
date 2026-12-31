module

public import OAI.NumberTheory.Langlands.LatticeModifications.FeedEcho
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CashierSample

/-! # Simultaneous sampling on a sparse system -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Lab _root_.Filter Catalog

-- Keep projection costs down
set_option backward.isDefEq.lazyProjDelta false

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ} {U : UFrame I}
  {G : Graph} {T : I → Graph} {S : DGCat.{0}}

namespace Lab.Catalog

/-- On the sparse graph, `x` sent by `F` is issued
from the `y`, via the partial maps `d`. -/
def Samples (B : Catalog U L) (d : ∀ i, G.Dap (T i)) (x : G.Rep S.Obj)
    (y : ∀ i, (T i).Rep (B.C i).Obj) (F : S ⟶ B.book.C) : Prop :=
  B.bup.Issues (fun i => (d i).fill (y i)) (x.post F.h)

variable {B : Catalog U L} {d : ∀ i, G.Dap (T i)} {x : G.Rep S.Obj}
    {y : ∀ i, (T i).Rep (B.C i).Obj} {F : S ⟶ B.book.C}

theorem Echoes.samples {V : Venue L} {x : G.Rep V.C.Obj} {F}
    (e : B.Echoes V x (fun i => (d i).fill (y i)) F) :
    B.Samples d x y F :=
  e.issues

namespace Samples

variable (s : B.Samples d x y F)
include s

theorem issues :
    B.bup.Issues (fun i => (d i).fill (y i)) (x.post F.h) := s

theorem unique (v : B.bup.Valid)
    {D : DGCat.{0}} {g : G.Rep D.Obj} {K : D ⟶ B.book.C}
    (t : B.Samples d g y K) :
    Nonempty (x.post F.h ≅ g.post K.h) :=
  s.issues.unique t.issues (lenient v)

theorem comp {D : DGCat.{0}} {g : G.Rep D.Obj} {K : D ⟶ S}
    (e : Nonempty (g.post K.h ≅ x)) :
    B.Samples d g y (K ≫ F) :=
  s.issues.iso (fun _ => ⟨Iso.refl _⟩)
    ⟨(g.postIso (K.hComp F) ≪≫ Graph.Rep.isoPost e.some F.h).symm⟩

variable (t : Graph.Dap.Total U.f d)
include t

theorem row (v : B.bup.Valid)
    {z : ∀ i, (T i).Rep (B.C i).Obj} (e : ∀ᶠ i in U.f, Nonempty (y i ≅ z i)) :
    B.Samples d x z F :=
  s.issues.change (lenient v) (t.fill_iso e)


theorem via {C : Catalog U M} (v : C.bup.Valid)
    {k : ∀ i, B.C i ⟶ C.C i} {K} (h : B.bup.Via C.bup id k K) :
    C.Samples d x (fun i => (y i).post (k i).h) (F ≫ K) :=
  ((h.issues s.issues).change (lenient v) (t.fill_post y _)).iso
    (fun _ => ⟨Iso.refl _⟩) ⟨(x.postIso (F.hComp K)).symm⟩

end Samples
end Lab.Catalog

namespace Scene.Dense

variable [SealLaw] {A : Scene L} {m : Seal.Mode} {u : G.Map A.seed}
    (s : A.Dense m u) (a : A.Ready)
include s a

theorem check_sample {B : Catalog U L} (v : B.bup.Valid)
    {d : ∀ i, G.Dap (T i)} {y : ∀ i, (T i).Rep (B.C i).Obj}
    {F : (A.sec m).C ⟶ B.book.C} (e : B.Samples d ((A.gen m).pre u) y F)
    {g : A.seed.Rep S.Obj} {K : S ⟶ B.book.C}
    (e' : B.Samples d (g.pre u) y K) :
    A.Check m B.book (g.post K.h) F :=
  (a.crop m u).check_base (a.pre u) s (e.unique v e').some

theorem check_across
    {P : I → Scene L} {n : Seal.Mode}
    {d : ∀ i, G.Dap (P i).seed} (t : Graph.Dap.Total U.f d)
    {F} (e : (family U (fun i => (P i).sec n)).Samples d
      ((A.gen m).pre u) (fun i => (P i).gen n) F)
    {g : A.seed.Rep S.Obj} {W : I → Venue M}
    {g' : ∀ i, (P i).seed.Rep (W i).C.Obj} {F'}
    (e' : (family U W).Samples d (g.pre u) g' F') :
    A.CheckAcrossSample m g U P n W g' F F' := by
  intro V v _ _ H K h k l
  exact s.check_sample a v ((e.via t v k).row t v l) (e'.via t v h)

theorem sample_unique {C : Catalog U L} (v : C.bup.Valid)
    {d : ∀ i, G.Dap (T i)} {y : ∀ i, (T i).Rep (C.C i).Obj}
    {F K : (A.sec m).C ⟶ C.book.C}
    (e : C.Samples d ((A.gen m).pre u) y F)
    (e' : C.Samples d ((A.gen m).pre u) y K)
    (j : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (C.book.P.price z))
    {r r' : ℝ}
    (h : A.Runs m C.book.P.price r F)
    (h' : A.Runs m C.book.P.price r' K) :
    F = K :=
  s.check_sample a v e' e j h' ⟨⟨Iso.refl _⟩,h⟩

end Scene.Dense
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.DG.Graph.Dap

open _root_.CategoryTheory _root_.Filter

variable {G H K : Graph}

/-- Partial pullbacks match on the overlap. -/
structure Overlap {C : Type*} [Category* C]
    (a : G.Dap H) (b : G.Dap K) (x : H.Rep C) (y : K.Rep C) where
  iso (v p q) : x.obj (a.obj v p) ≅ y.obj (b.obj v q)
  nat {v w} (e : G.edge v w) (h k p q r s) :
    x.map (a.map e h p r) ≫ (iso w r s).hom =
      (iso v p q).hom ≫ y.map (b.map e k q s)

namespace Overlap
variable {C : Type*} [Category* C]
    {a : G.Dap H} {b : G.Dap K} {x : H.Rep C} {y : K.Rep C}
    (m : Overlap a b x y)

def congr {z : K.Rep C} (f : y ≅ z) : Overlap a b x z where
  iso v p q := m.iso v p q ≪≫ Rep.isoAt f _
  nat e h k p q r s := by
    change _ ≫ _ ≫ f.hom.app _ = (_ ≫ f.hom.app _) ≫ _
    rw [← Category.assoc,m.nat e h k p q,Category.assoc,f.hom.naturality,
      Category.assoc]

end Overlap

variable {I : Type} {l : Filter I} {T S : I → Graph}
    {X : I → Type*} [∀ i, Category* (X i)] [∀ i, Limits.HasZeroObject (X i)]
    [∀ i, Limits.HasZeroMorphisms (X i)]
    {a : ∀ i, G.Dap (T i)} {b : ∀ i, G.Dap (S i)}
    {x : ∀ i, (T i).Rep (X i)} {y : ∀ i, (S i).Rep (X i)}

theorem glimmers_overlap (u : Total l a) (w : Total l b)
    (m : ∀ᶠ i in l, Nonempty (Overlap (a i) (b i) (x i) (y i))) :
    Glimmers l (fun i => (a i).fill (x i)) (fun i => (b i).fill (y i)) := by
  apply Glimmers.of_partial
    (fun i v => Nonempty (Overlap (a i) (b i) (x i) (y i)) ∧
      (a i).ok v ∧ (b i).ok v)
    (fun v => m.and ((u.ok v).and (w.ok v)))
    (fun i v h => (a i).iso _ _ h.2.1 ≪≫ h.1.some.iso _ _ _ ≪≫ ((b i).iso _ _ h.2.2).symm)
  intro v z e
  filter_upwards [u.has e,w.has e] with i h k p q
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc,(a i).nat _ e h p.2.1,Category.assoc]
  congr 1
  rw [← Category.assoc,p.1.some.nat e h k _ p.2.2,Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp,← Category.assoc, ← (b i).nat _ e k p.2.2]
  simp

end OAI.NumberTheory.Langlands.DG.Graph.Dap

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Samples

open _root_.CategoryTheory DG _root_.Filter Graph.Dap

variable {ι I : Type} {L : Lab ι} {U : UFrame I}
  {G H : Graph} {T S : I → Graph} {D : DGCat.{0}}
  {B : Catalog U L} {x : G.Rep D.Obj}
  {y : ∀ i, (T i).Rep (B.C i).Obj} {z : ∀ i, (S i).Rep (B.C i).Obj}
  {a : ∀ i, G.Dap (T i)} {b : ∀ i, H.Dap (S i)}
  {F : D ⟶ B.book.C}

/-- Restrict a sampling identity. -/
theorem restrict (s : B.Samples a x y F)
    (v : B.bup.Valid) (r : H.Map G) (t : Total U.f a) (u : Total U.f b)
    (m : ∀ᶠ i in U.f, Nonempty (Overlap ((a i).pre r) (b i) (y i) (z i))) :
    B.Samples b (x.pre r) z F :=
  (s.issues.pre r).change (lenient v)
    ((t.fill_pre r y).trans (glimmers_overlap (t.pre r) u m))

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.Samples
