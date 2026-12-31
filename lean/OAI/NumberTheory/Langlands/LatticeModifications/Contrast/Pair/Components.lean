module

public import OAI.NumberTheory.Langlands.LatticeModifications.Contrast
public import OAI.NumberTheory.Langlands.AG.Grass.API
import Mathlib.RingTheory.SimpleModule.Rank
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Grass.Irred
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.StalkSmooth
import OAI.NumberTheory.Langlands.AG.IntegralChart

import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.HasRankExact

/-! # The two components -/

public section
noncomputable section
open CategoryTheory Function

namespace OAI.NumberTheory.Langlands.LatticeModifications.Contrast.Pair

open Langlands
open Langlands.AG Space

variable {k : Type} [Field k] {X : Space k} (P : Pair X)
  {A : CommAlgCat.{0} k}

private lemma ker_zero (x : X A) (v : P.bundle.obj x) :
    v ∈ (P.zero.app x).pt.kernel ↔ v.2 = 0 := Iff.rfl

lemma mem_zero (y : P.space A) :
    y ∈ Set.range P.zero.app ↔ P.a.appL y = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    apply LinearMap.ext
    intro v
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((ker_zero P x (v,0)).mpr rfl)
  · intro h
    let q : (P.L.sheaf.obj y.base × P.M.sheaf.obj y.base) →ₗ[A] P.Q.sheaf.obj y := (Grass.q P.bundle 1).appL y
    let g := q.comp (LinearMap.inr A _ _)
    have e (v : P.bundle.obj y.base) : q v = g v.2 := by
      rcases v with ⟨u,v⟩
      have r : q (u,0) = 0 := LinearMap.congr_fun h u
      change q (u,v) = q (0,v)
      rw [show (u,v) = (u,0) + (0,v) by simp, map_add,r,zero_add]
    have hg : Surjective g := by
      intro v
      obtain ⟨v,rfl⟩ := (show Surjective q from Grass.surjective_q_app y) v
      exact ⟨_,(e v).symm⟩
    have hi := (P.M.isLine y.base).injective_of_surjective (P.Q.isLine y) hg
    refine ⟨y.base,congrArg (Grass.Point.mk y.base) (QuotientPoint.ext ?_)⟩
    ext v
    refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero y.pt.kernel)
    change v.2 = 0 ↔ q v = 0
    rw [e, map_eq_zero_iff g hi]

lemma square : IsPullback P.up P.vert.π P.next.π P.zero :=
  Grass.isPullback ..

lemma mem_up (y : P.next.space A) :
    y ∈ Set.range P.up.app ↔ P.a.appL (P.next.π.app y) = 0 := by
  rw [← mem_zero]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,(P.square.w_app z).symm⟩
  · rintro ⟨x,h⟩
    obtain ⟨z,h,-⟩ := P.square.exists_app _ _ h.symm
    exact ⟨_,h⟩

@[expose] def infSec : X ⟶ P.space :=
  Grass.lift (𝟙 X) P.bundle P.L.isLine (QC.fst _ _) (fun _ _ a => ⟨(a,0),rfl⟩)

lemma disjoint (x : X.Pt) : ptMap P.infSec x ∉ Set.range (ptMap P.zero) := by
  rintro ⟨y,e⟩
  obtain ⟨z,-⟩ := (pb.isPullback P.zero P.infSec).exists_pt _ _ e
  induction z using Pt.inductionField with
  | point K z =>
    have h := (pb.isPullback P.zero P.infSec).w_app z
    have hr := (P.mem_zero _).mp ⟨_,h⟩
    let w := (pb.snd P.zero P.infSec).app z
    have hpos : 0 < Module.finrank (CommAlgCat.of k K) (P.L.sheaf.obj w) := by
      rw [(P.L.isLine w).finrank]
      decide
    have := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨v,hv⟩ := exists_ne (0 : P.L.sheaf.obj w)
    apply hv
    change (v,0) ∈ (P.infSec.app w).pt.kernel
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hr v)

section

variable {R : Type} [CommRing R]
    {M N T : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup T] [Module R T]
    (a : M →ₗ[R] N) (b : N →ₗ[R] T)

private lemma split_l (h : Surjective a) : b.comp a = 0 ↔ b = 0 :=
  ⟨fun e => LinearMap.ext fun x => by obtain ⟨x,rfl⟩ := h x; exact LinearMap.congr_fun e x,
   by rintro rfl; simp⟩

private lemma split_r (h : Injective b) : b.comp a = 0 ↔ a = 0 :=
  ⟨fun e => LinearMap.ext fun x => h ((LinearMap.congr_fun e x).trans (map_zero b).symm),
   by rintro rfl; simp⟩

private lemma split_f (h : IsSimpleModule R N) : b.comp a = 0 ↔ b = 0 ∨ a = 0 := by
  by_cases e : a = 0
  · simp [e]
  rw [split_l _ _ (LinearMap.surjective_of_ne_zero e), or_iff_left e]

end

theorem split : Split P where
  field K _ _ y := by
    rw [mem_zero,mem_up]
    exact split_f (P.a.appL (P.next.π.app y)) (P.next.a.appL y) (isSimpleModule_iff_finrank_eq_one.mpr
      (P.Q.isLine (P.next.π.app y)).finrank)
  left y h := by
    rw [mem_zero]
    exact split_l (P.a.appL (P.next.π.app y)) (P.next.a.appL y) h.2
  right y h := by
    rw [mem_up]
    exact split_r (P.a.appL (P.next.π.app y)) (P.next.a.appL y) h.1

variable [Grass.API]

private structure Tower (X : Space k) (d : ℕ) : Prop where
  irred : IrreducibleSpace X.Pt
  scheme : IsScheme X
  red : Reduced X
  proper : Proper (toPt X)
  pure : FibersPureDim (toPt X ≫ (ptIso k).hom) d

omit [Grass.API] in
private lemma Tower.integral {d} (h : Tower X d) : IntegralDim X d := by
  have := h.scheme
  have := h.irred
  have := pt_quasiSober X
  have hp : PureDim X d := h.pure (K := baseAlg k) (Field.toIsField k) (.id_horiz _)
  exact ⟨⟨h.proper,hp.dim_le⟩,h.scheme,hp.dim_eq,h.irred,h.red⟩

omit [Grass.API] in
private lemma towerPt : Tower (pt k) 0 where
  irred := (ptHomeo (ptIso k).symm).surjective.irreducibleSpace
    (ptHomeo (ptIso k).symm).continuous
  scheme := inferInstance
  red := (OpenImm.of_isIso (ptIso k).hom).etale.smooth.reduced (reduced_spec _)
  proper := Proper.of_isIso (𝟙 (pt k))
  pure := (OpenImm.of_isIso (ptIso k).hom).etale.fibersPureDim

private lemma tower {d} (h : Tower X d) : Tower P.space (1+d) := by
  have := h.irred
  have := h.scheme
  have := Grass.scheme P.bundle 1
  have hp := Grass.proper_π (M:=P.bundle) (fun _ x => (P.rank x).finite) 1
  have hs := Grass.smooth_π P.rank.isBundle 1
  refine ⟨Grass.irreducible_proj P.rank (by decide), inferInstance,
    hs.reduced h.red,hp.comp h.proper,?_⟩
  exact (Grass.fibersPureDim_π P.rank 1).comp h.pure
    hp.finiteType.locallyFiniteType.locallyFiniteExpansion
    (h.proper.comp (Proper.of_isIso (ptIso k).hom)).finiteType.locallyFiniteType.locallyFiniteExpansion hs.flat

lemma closed : ClosedImm P.zero :=
  ClosedImm.of_comp (ClosedImm.of_isIso (𝟙 X)) (Grass.separated_π P.bundle 1)

private lemma components (h : Tower X 1) : Components P := by
  have := h.irred
  obtain ⟨x⟩ : Nonempty X.Pt := inferInstance
  have hg := P.tower h
  refine ⟨h.integral, hg.integral, (P.vert.tower h).integral,
    (P.next.tower hg).integral, P.next.closed,
    P.closed.base P.square.flip,P.closed,rfl,P.square,P.next.mem_zero,
    fun y => P.mem_up y,P.mem_zero,?_,?_⟩
  · intro g
    let y := ptMap P.infSec x
    apply P.disjoint x
    rw [P.square.range_ptMap] at g
    have e : ptMap P.next.π (ptMap P.next.zero y) = y :=
      (ptMap_comp ..).symm.trans (ptMap_id y)
    change y ∈ _
    exact e ▸ (g (Set.mem_range_self y) :
      ptMap P.next.π (ptMap P.next.zero y) ∈ Set.range (ptMap P.zero))
  · rw [P.square.range_ptMap]
    intro g
    let y := ptMap P.zero x
    apply P.next.disjoint y
    refine g ?_
    rw [Set.mem_preimage, ← ptMap_comp]
    exact (ptMap_id y).symm ▸ (show y ∈ Set.range (ptMap P.zero) from Set.mem_range_self _)

theorem start_components : Components (start k) :=
  components _ ((basePair k).tower towerPt)

end OAI.NumberTheory.Langlands.LatticeModifications.Contrast.Pair
