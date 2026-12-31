module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Detection
import OAI.NumberTheory.Langlands.DG.Quasi
import OAI.NumberTheory.Langlands.Roofs
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.TwNatural
import OAI.NumberTheory.Langlands.TriCat.TriShift

/-!
# Enhanced strictification and transfer along the inclusion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open DG Cube Filter

private lemma full {C D : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    [Category.{0} D] [Preadditive D] [Linear ℚ D]
    (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful] :
    (cpx.map F).QFF := by
  intro X Y
  refine Chain.quasiIso_of_bijective _ ?_
  change Function.Bijective
    (fun f : cmat X Y => fun (i : X.idx) (j : Y.idx) => F.map (f i j))
  exact ⟨fun _ _ h => funext fun i => funext fun j => F.map_injective (congrFun (congrFun h i) j),
    fun g => ⟨fun i j => F.preimage (g i j), funext fun _ => funext fun _ => F.map_preimage _⟩⟩

namespace Lights
variable [Serre.Available.{0}] [RoofLaw] [FoilLaw] (k : S.Lights)

include k

lemma fractions :
    Fractions S.test.null (S.inc.h ⋙ S.testL.q.h) := by
  have := (full S.inclusion.f).full
  have e : S.test.null = fun X => S.testL.null (S.inc.obj X) :=
    funext fun X => propext ⟨promotes X,k.reflects X⟩
  rw [e]
  have : (S.inc.h ⋙ S.testL.q.h).Additive := inferInstance
  refine S.testL.verdier.toFractions.restrict
    (A := S.testL.Tw.triCat) (B := S.testL.T.triCat) (C := S.test.Tw.triCat)
    S.inc.h ?_ ?_
  · exact S.inc.exact.comp S.testL.q.exact
  intro X
  obtain ⟨z⟩ := k.toStageL.hoist X
  exact ⟨z.target,z.arrow,z.unit k.toStageL⟩

theorem comparison :
    ∃ F : Enh S.test.T S.testL.T,
      F.h.IsEquivalence ∧ F.comp S.test.q = S.testL.q.comp S.inc.enh := by
  obtain ⟨(F : Enh S.test.T S.testL.T),e⟩ := S.test.Tw.quotient_desc S.test.rel (S.testL.q.comp S.inc.enh)
    (fun X t => S.testL.null_iff.mp (S.testL.null_of_rel (S.inclusion.preserves X t)))
  have : F.h.Additive := inferInstance
  refine ⟨F, S.test.verdier.toFractions.equivalence
    (A := S.test.Tw.triCat) (B := S.test.T.triCat) (C := S.testL.T.triCat)
    F.h F.exact ?_,e⟩
  change F.comp S.test.q = _ at e
  rw [← F.comp_h,e,S.testL.q.comp_h,S.inc.enh_h]
  exact k.fractions

end Lights

variable {σ : Type} [Finite σ] {d : σ → ℕ} {s : Lab.Stencil σ S.F}

/-- Literal image of a pencil. -/
@[implicit_reducible]
def widerPencil (p : S.test.Pencil d s) : S.testL.Pencil d s where
  f := p.f ⋙ S.inclusion.f
  rank := p.rank
  label := p.label
  koszul x i _ hh := by
    rw [← Functor.assoc, ← map_tot]
    exact Lights.promotes _ (p.koszul x i hh)

variable [RoofLaw]

lemma resolvesL (a : S.StageL) (h : S.test.Resolves) :
    S.testL.Resolves := by
  intro P t X
  obtain ⟨z⟩ := a.hoist X
  obtain ⟨v,t⟩ := t
  obtain ⟨Y,d,f,i⟩ := h (fun p => P (wider p)) ⟨v,fun p => t (wider p)⟩ z.target
  refine ⟨S.inc.obj Y,d,z.arrow ≫ S.inc.h.map f,?_⟩
  rw [Functor.map_comp]
  have := z.unit a
  suffices IsIso (S.testL.q.h.map (S.inc.h.map f)) by infer_instance
  obtain ⟨Z,_,tri⟩ := S.test.Tw.triCat.cone f
  exact (S.testL.q.exact (S.inc.exact tri)).iso₁_iff.mpr
    (S.testL.null_iff.mp (Lights.promotes Z
      (S.test.null_iff.mpr ((S.test.q.exact tri).iso₁_iff.mp i))))

omit [RoofLaw] in
private lemma transport {C D : TriCat} {F : C ⥤ D} [F.Full]
    (h : TriCat.Exact F) {X Y : C} {A B : D}
    (a : A ≅ F.obj X) (b : B ≅ F.obj Y) {n}
    (v : Subsingleton (X ⟶ C.shift Y n)) : Subsingleton (A ⟶ D.shift B n) := by
  let j := (D.shift_iso b n).some ≪≫ (h.shift Y n).some.symm
  constructor
  intro f g
  rw [← cancel_mono j.hom, ← cancel_epi a.inv]
  generalize a.inv ≫ f ≫ j.hom = m, a.inv ≫ g ≫ j.hom = k
  exact (F.map_preimage m).symm.trans ((congrArg F.map (Subsingleton.elim ..)).trans (F.map_preimage k))

omit [RoofLaw] in
lemma StageL.step (a : S.StageL) (x : S.PacketL) :
    ∃ u : S.Spur, u.on x := by
  obtain ⟨u,h,-⟩ := a.build (Set.finite_singleton x) a.ready.key.basic.bank le_rfl
  exact ⟨u,h x rfl⟩

open _root_.CategoryTheory Limits Functor Preadditive in
theorem Lights.good [Serre.Available.{0}] [FoilLaw] (k : S.Lights)
    (h : S.test.Good) : S.testL.Good := by
  obtain ⟨F,eqv,w⟩ := k.comparison
  have gen : S.test.gen ⋙ F.h = S.inclusion.f ⋙ S.testL.gen := by
    rw [Test.gen,Functor.assoc,← F.comp_h,w,
      DGCat.Obj.comp_h,Strict.enh_h,← Functor.assoc,cpx.ι_map,Functor.assoc]
    rfl
  have step (x : S.PacketL) : ∃ p, S.test.label p = S.testL.label x ∧ S.test.rank p = S.testL.rank x ∧
      Nonempty (S.testL.gen.obj x ≅ F.h.obj (S.test.gen.obj p)) := by
    obtain ⟨u,d⟩ := k.step x
    have := u.unit k.toStageL d
    exact ⟨_,u.lab d,u.equalRank d,
      ⟨asIso (S.testL.gen.map (u.den d)) ≪≫ (eqToIso gen.symm).app _⟩⟩
  refine ⟨⟨fun x => (boundL x).nonneg,?_,?_,?_⟩,resolvesL k.toStageL h.resolves,?_⟩
  · intro x r hr
    obtain ⟨p,l,r⟩ := h.realize x r hr
    exact ⟨wider p,l,r⟩
  · intro x z
    obtain ⟨p,_,rp,⟨e⟩⟩ := step x
    exact (F.h.map_isZero (h.zero (rp.trans z))).of_iso e
  · intro x y z a b d
    obtain ⟨p,l,r,⟨e⟩⟩ := step x
    obtain ⟨q,m,s,⟨f⟩⟩ := step y
    obtain ⟨u,n,t,⟨g⟩⟩ := step z
    rw [← r,← s,← t] at d
    obtain ⟨i⟩ := h.split (by rw [l,m,a]) (by rw [l,n,b]) d
    have := preservesBinaryBiproducts_of_preservesBinaryProducts F.h
    exact ⟨e ≪≫ F.h.mapIso i ≪≫ F.h.mapBiprod _ _ ≪≫ Limits.biprod.mapIso f.symm g.symm⟩
  · intro x y g n mn
    obtain ⟨p,l,_,⟨e⟩⟩ := step x
    obtain ⟨q,m,_,⟨f⟩⟩ := step y
    rw [← l,← m] at g
    exact transport F.exact e f (h.concentrated p q g n mn)

theorem Lights.rich [Serre.Available.{0}] [FoilLaw] (k : S.Lights)
    {n} (h : S.test.Rich n) : S.testL.Rich n := by
  refine ⟨k.good h.toGood,h.finite,fun x v => ?_⟩
  obtain ⟨_,b,⟨p⟩⟩ := h.pencil x v
  exact ⟨_,b,⟨widerPencil p⟩⟩

open Probe

/-- Pencil the literal atlas formula `box`, `arrow` (all levels and powers). -/
structure LiteralL (S : Stock M) {s : Lab.Stencil σ S.F} (A : Atlas M d) (o : Entry I Idle)
    (θ : σ → ℚ →+ Entry I Idle) (p : S.testL.Pencil d s) : Prop where
  ok (x) : S.OKL (A.sheet o θ x)
  go {x y} (f : bundle d x ⟶ bundle d y) :
    S.bookL.Go false (A.sheet o θ x) (A.sheet o θ y) (A.arrow f)
  obj (x) : p.f.obj (bundle d x) = ⟨_,ok x⟩
  map {x y} (f : bundle d x ⟶ bundle d y) :
    p.f.map f ≫ eqToHom (obj y) =
      eqToHom (obj x) ≫ S.bookL.arrow _ _ (A.arrow f)

omit [RoofLaw] in
lemma Literal.widen {A : Atlas M d} {o θ} {p : S.test.Pencil d s}
    (h : S.Literal A o θ p) : S.LiteralL A o θ (widerPencil p) where
  ok _ := okL (h.ok _)
  go f := goL.mp (h.go f)
  obj x := congrArg wider (h.obj x)
  map f := by
    have k := congrArg S.inclusion.f.map (h.map f)
    rw [Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map] at k
    refine k.trans (congrArg (_ ≫ ·) ?_)
    exact Inclusion.widen_arrow (h.go f)

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
