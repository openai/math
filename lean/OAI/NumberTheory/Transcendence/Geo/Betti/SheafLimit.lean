module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Colimit
import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange

/-!
# Cohomology on a compact subspace as limit

Continuity for constant sheaf cohomology, also diagrammatic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open CategoryTheory Opposite Topology

abbrev sheafSec (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X] :=
  (sheafTheory A).obj (op (TopCat.of X))
abbrev sheafMap (A : Type) [AddCommGroup A]
    {X K : Type} [TopologicalSpace X] [TopologicalSpace K] (u : C(K,X)) :
    sheafSec A X ⟶ₖ sheafSec A K :=
  (sheafTheory A).map (TopCat.ofHom u).op

variable (A : Type) [AddCommGroup A] {X K : Type} [TopologicalSpace X] [TopologicalSpace K]

lemma sheafMap_id :
    sheafMap A (.id X) = .id _ :=
  (sheafTheory A).map_id _

lemma sheafMap_comp {Y : Type} [TopologicalSpace Y] (u : C(K,X)) (v : C(Y,K)) :
    sheafMap A (u.comp v) = (sheafMap A v).comp (sheafMap A u) :=
  (sheafTheory A).map_comp (TopCat.ofHom u).op (TopCat.ofHom v).op

open CxSh in
private lemma godFactor [CompactSpace K] [T2Space X] (u : C(K,X)) (hu : IsEmbedding u) :
    ∃ (M : Cx.{0}) (r : sheafSec A X ⟶ₖ M) (s : M ⟶ₖ sheafSec A K),
      s.comp r = sheafMap A u ∧ s.Qiso ∧
      (∀ n, Function.Surjective (r.f n)) ∧
      ∀ n x y, r.f n x = r.f n y → ∃ U, IsOpen U ∧ Set.range u ⊆ U ∧
        ∀ {Y : Type} [TopologicalSpace Y] (v : C(Y,X)), Set.range v ⊆ U →
          (sheafMap A v).f n x = (sheafMap A v).f n y := by
  have := hu.t2Space
  let G := TopSite.map u
  let F := CxSh.const (TopSite X) (Cx.single 0 A)
  let B := CxSh.const (TopSite K) (Cx.single 0 A)
  let a : F.Arrow B := Arrow.const G (.id _)
  let N := G.pullCx F.god
  let S : N.Hom B.god := ⟨a.god.app, a.god.map⟩
  have hd : (Set.range u).PairwiseDisjoint 𝓝 := fun _ _ _ _ h => disjoint_nhds_nhds.mpr h
  refine ⟨N.globalCx, (G.pullCxArrow F.god).global, S.onGlobal, rfl,
    ?_, F.flabby_god.surj_global_pull hu hd, ?_⟩
  · have hf : F.BoundedBelow := ⟨0,fun _ => Cx.single.isGE⟩
    have hb : B.BoundedBelow := ⟨0,fun _ => Cx.single.isGE⟩
    exact (F.flabby_god.pull_soft hu hd).global_qiso B.flabby_god.soft
      (hf.god.imp fun _ h _ => h _) hb.god
      (fun p => (a.qiso_god_app_iff hf hb p).mpr Cx.Hom.qiso_id)
  · intro n x y e
    let eval (z : X) := (F.god.gEval z).f n
    have reg (s : F.god.globalCx.E n) (z) :
        (F.god.sheets n).RegAt z (fun p => eval p s) :=
      Sheets.global_iff_regAt.mp (global_gEval s) z
    refine ⟨{z | eval z x = eval z y}, isOpen_iff_mem_nhds.mpr fun z hz =>
      (reg x z).eventuallyEq (reg y z) hz, ?_, ?_⟩
    · rintro _ ⟨z,rfl⟩
      exact congrArg ((N.gEval z).f n) e
    · intro Y _ v hv
      let b := (CxSh.Arrow.const (TopSite.map v) (.id (Cx.single 0 A))).god
      change b.global.f n x = b.global.f n y
      exact section_ext fun z _ =>
        congrArg ((b.app z).f n) (show eval (v z) x = eval (v z) y from hv ⟨z,rfl⟩)

lemma extend_compact [CompactSpace K] [T2Space X]
    (u : C(K,X)) (hu : IsEmbedding u) (n : ℤ) (x : (sheafSec A K).H n) :
    ∃ U, IsOpen U ∧ Set.range u ⊆ U ∧
      ∀ {Y : Type} [TopologicalSpace Y] (v : C(Y,X)) (w : C(K,Y)), v.comp w = u →
        Set.range v ⊆ U → ∃ y, (sheafMap A w).H n y = x := by
  obtain ⟨M,r,s,e,q,hr,h⟩ := godFactor A u hu
  obtain ⟨z,rfl⟩ := (q n).2 x
  obtain ⟨t,ht,rfl⟩ := M.cl_surj z
  obtain ⟨t,rfl⟩ := hr _ t
  have van : r.f (n+1) ((sheafSec A X).d rfl t) = r.f (n+1) 0 := by
    rw [map_zero, ← r.comm, (Cx.cycle_iff rfl _).mp ht]
  obtain ⟨U,ho,hu',hU⟩ := h _ _ _ van
  refine ⟨U,ho,hu', fun v w eqn hv => ?_⟩
  have cyc := hU v hv
  rw [map_zero, ← Cx.Hom.comm, ← Cx.cycle_iff] at cyc
  refine ⟨(sheafSec A _).cl ((sheafMap A v).f n t), ?_⟩
  rw [Cx.Hom.H_cl _ cyc, Cx.Hom.H_cl _ ht]
  rw [← eqn, sheafMap_comp] at e
  exact congrArg _ (Cx.Hom.congr_f e.symm t)

lemma zero_near_compact [CompactSpace K] [T2Space X]
    (u : C(K,X)) (hu : IsEmbedding u) (n : ℤ)
    (x : (sheafSec A X).H n) (hx : (sheafMap A u).H n x = 0) :
    ∃ U, IsOpen U ∧ Set.range u ⊆ U ∧
      ∀ {Y : Type} [TopologicalSpace Y] (v : C(Y,X)),
        Set.range v ⊆ U → (sheafMap A v).H n x = 0 := by
  obtain ⟨M,r,s,e,q,hr,h⟩ := godFactor A u hu
  obtain ⟨t,ht,rfl⟩ := (sheafSec A X).cl_surj x
  rw [← e, Cx.Hom.comp_H, AddMonoidHom.comp_apply] at hx
  have hy : r.H n ((sheafSec A X).cl t) = 0 := (q n).1 (hx.trans (map_zero _).symm)
  have en : n-1+1=n := by omega
  rw [Cx.Hom.H_cl _ ht, Cx.cl_eq_zero (ht.map _), Cx.bdry_iff en] at hy
  obtain ⟨b,hb⟩ := hy
  obtain ⟨b,rfl⟩ := hr _ b
  rw [r.comm] at hb
  obtain ⟨U,ho,hu',hU⟩ := h _ _ _ hb
  refine ⟨U,ho,hu', fun v hv => ?_⟩
  rw [Cx.Hom.H_cl _ ht, ← hU v hv, ← Cx.Hom.comm, Cx.cl_d]

variable {I : Type*} [Preorder I]

structure Shrink (X : I → TopCat.{0}) (step : ∀ ⦃i j⦄, i ≤ j → (X j ⟶ X i))
    (ι : ∀ i, C(K, X i)) : Prop where
  compact : CompactSpace K
  separated i : T2Space (X i)
  embed i : IsEmbedding (ι i)
  near i (U : Set (X i)) : IsOpen U → Set.range (ι i) ⊆ U →
    ∃ j, ∃ e : i ≤ j, Set.range (step e).hom ⊆ U

lemma sheaf_limit [Nonempty I] (X : I → TopCat.{0})
    (step : ∀ ⦃i j⦄, i ≤ j → (X j ⟶ X i)) (ι : ∀ i, C(K, X i))
    (refl : ∀ i, step (le_refl i) = 𝟙 _)
    (trans : ∀ {i j k : I} (e : i ≤ j) (f : j ≤ k), step (e.trans f) = step f ≫ step e)
    (incl : ∀ {i j} (e : i ≤ j), (step e).hom.comp (ι j) = ι i)
    (h : Shrink X step ι) :
    Cx.IsHColim (fun _ _ e => sheafMap A (step e).hom) (fun i => sheafMap A (ι i)) := by
  have := h.compact
  have := h.separated
  intro n
  refine IsDirectLimit.of_add (fun i x => ?_) (fun e f x => ?_) (fun e x => ?_)
    (fun x => ?_) (fun {i x} hx => ?_)
  · dsimp only
    rw [refl, TopCat.hom_id, sheafMap_id, Cx.Hom.id_H]
    rfl
  · dsimp only
    rw [trans e f, TopCat.hom_comp, sheafMap_comp, Cx.Hom.comp_H]; rfl
  · dsimp only
    rw [← incl e, sheafMap_comp, Cx.Hom.comp_H]; rfl
  · let i : I := Classical.ofNonempty
    obtain ⟨U,o,u,l⟩ := extend_compact A (ι i) (h.embed i) n x
    obtain ⟨j,e,v⟩ := h.near i U o u
    exact ⟨j,l _ _ (incl e) v⟩
  · obtain ⟨U,o,u,l⟩ := zero_near_compact A (ι i) (h.embed i) n x hx
    obtain ⟨j,e,v⟩ := h.near i U o u
    exact ⟨j,e,l _ v⟩


variable {J : Type*} [Category* J]

abbrev sheafCellMap (W : Cell J) (A : Type) [AddCommGroup A] (n : ℤ)
    {X Y : J ⥤ TopCat.{0}} (t : Y ⟶ X) : W.HSh X A n →+ W.HSh Y A n :=
  (topSites.preMap t).restrict W A n

attribute [local irreducible] CxSh.Arrow.rg CxSh.god
lemma cell_limit [IsDirectedOrder I] [Nonempty I]
    (X : I → J ⥤ TopCat.{0}) (K : J ⥤ TopCat.{0})
    (step : ∀ ⦃i j⦄, i ≤ j → (X j ⟶ X i)) (ι : ∀ i, K ⟶ X i)
    (refl : ∀ i, step (le_refl i) = 𝟙 _)
    (trans : ∀ {i j k : I} (e : i ≤ j) (f : j ≤ k), step (e.trans f) = step f ≫ step e)
    (incl : ∀ {i j} (e : i ≤ j), ι j ≫ step e = ι i)
    (W : Cell J)
    (h : ∀ a, Shrink (fun i => (X i).obj (W.X a)) (fun _ _ e => (step e).app (W.X a))
      (fun i => ((ι i).app (W.X a)).hom))
    (n : ℤ) :
    IsDirectLimit.Add (fun _ _ e => sheafCellMap W A n (step e))
      (fun i => sheafCellMap W A n (ι i)) := by
  let m {S T : J ⥤ TopCat.{0}} (u : T ⟶ S) :
      Cx.NatX (S.op ⋙ sheafTheory A) (T.op ⋙ sheafTheory A) :=
    .ofNatTrans (Functor.whiskerRight (NatTrans.op u) _)
  have comp {S T V : J ⥤ TopCat.{0}} (u : T ⟶ S) (v : V ⟶ T) :
      m (v ≫ u) = (m v).comp (m u) := Cx.NatX.ext fun j =>
    sheafMap_comp A (u.app j.unop).hom (v.app j.unop).hom
  refine W.isHColim_cohNat (fun _ _ e => m (step e)) (fun i => m (ι i)) ?_ ?_ ?_ ?_ n
  · intro i
    rw [refl i]
    exact Cx.NatX.ext fun _ => sheafMap_id A
  · intro _ _ _ e f
    rw [trans e f]; exact comp _ _
  · intro _ _ e
    rw [← comp, incl]
  · intro a
    exact sheaf_limit A _ (fun _ _ e => (step e).app _) (fun i => ((ι i).app _).hom)
      (fun i => NatTrans.congr_app (refl i) _)
      (fun e f => NatTrans.congr_app (trans e f) _)
      (fun e => congrArg TopCat.Hom.hom (NatTrans.congr_app (incl e) _))
      (h a)

end OAI.NumberTheory.Transcendence.Betti
