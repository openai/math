module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pruning.Pruning
public import OAI.NumberTheory.Langlands.AG.FiniteRoot
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.MeadowIso
import OAI.NumberTheory.Langlands.AG.Widen
import OAI.NumberTheory.Langlands.AG.ChartedCut
import OAI.NumberTheory.Langlands.AG.ChartBuild.Cover
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.ChowDegree
import OAI.NumberTheory.Langlands.AG.Immersion

/-!
# Dimensions in meadow coordinates

Uses the local dimensions lemmas of Widen for isolation and free variables;
cuts by bundle sections. Lifting follows by making room in free variables,
then cutting equations to return to the graph and using isolation to force the
projection to be the required generization.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.PruningProof

open Langlands

noncomputable section

open _root_.CategoryTheory Langlands.AG Space

variable {G : Ground} {ι κ : Type} {X Y : Space G.k}

private def forget (G : Ground) (ι : Type) : G.meadow ι ⟶ G.unitFlat ι :=
  G.meadowPerf ι ≫ perfection.proj G.p _

private lemma equiv (G : Ground) (ι : Type) : PerfectEquiv G.p (forget G ι) :=
  (PerfectEquiv.of_isIso G.p (G.meadowPerf _)).comp (PerfectEquiv.proj _ _)

variable [Finite ι]

private def diff (a b : X ⟶ G.unitFlat ι) : (QC.free X ι).Sec where
  eval z := Finsupp.equivFunOnFinite.symm ((a.app z).2 - (b.app z).2)
  naturality := by
    rintro A B z _ φ rfl
    rw [a.naturality, b.naturality]
    exact Finsupp.ext (fun _ => map_sub φ.hom _ _)

private lemma diff_zero (a b : X ⟶ G.unitFlat ι) {A : G.Alg} (z : X A) :
    (diff a b).eval z = 0 ↔ a.app z = b.app z := by
  change (_ : ι →₀ A) = 0 ↔ _
  rw [← Finsupp.equivFunOnFinite.injective.eq_iff]
  change (a.app z).2 - (b.app z).2 = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨Prod.ext rfl, congrArg _⟩

variable [ChartDimAPI G.k]

private lemma eqCut (hx : Charted X) (j : Y ⟶ X) (a b : X ⟶ G.meadow ι)
    (sq : j ≫ a = j ≫ b)
    (lift : ∀ {A} (t : X A), a.app t = b.app t → ∃ y, j.app y = t)
    {x : X.Pt} {z : Y.Pt} (h : x ⤳ ptMap j z) :
    ∃ w, x ⤳ ptMap j w ∧ ptMap j w ⤳ ptMap j z ∧
      dimCl x ≤ dimCl (ptMap j w) + Nat.card ι := by
  let s := diff (a ≫ forget _ _) (b ≫ forget _ _)
  have mem : ptMap j z ∈ s.zeroSet := by
    clear h
    induction z using Pt.inductionField with | point K t =>
    rw [ptMap_point, s.zeroSet_field]
    exact (diff_zero ..).mpr (congrArg (fun m => (forget ..).app (m.app t)) sq)
  obtain ⟨y, hy, h₁, h₂, d⟩ := hx.cut (QC.free_hasRank _ _) h mem
  have hit : y ∈ Set.range (ptMap j) := by
    clear h₁ h₂ d
    induction y using Pt.inductionField with | point K t =>
    rw [s.zeroSet_field] at hy
    have e := (diff_zero ..).mp hy
    obtain ⟨B, _, φ, hh⟩ := exists_perfect_homeomorph G.p (CommAlgCat.of G.k K)
    obtain ⟨q, hq⟩ := hh.surjective ⊥
    obtain ⟨w, hw⟩ := lift (X.map φ t) ((equiv G ι B).injective (by
      rw [a.naturality, b.naturality, Hom.naturality, Hom.naturality]
      exact congrArg _ e))
    exact ⟨point w q, by rw [ptMap_point, hw, point_map, hq]⟩
  obtain ⟨w, rfl⟩ := hit
  exact ⟨w, h₁, h₂, d⟩

private lemma cut (hx : Charted X) {f : X ⟶ G.meadow ι} {a : pt G.k ⟶ G.meadow ι}
    {x z : X.Pt} (h : x ⤳ z) (e : ptMap f z = bpt a) :
    ∃ y, x ⤳ y ∧ y ⤳ z ∧ ptMap f y = bpt a ∧ dimCl x ≤ dimCl y + Nat.card ι := by
  obtain ⟨u, rfl⟩ : z ∈ Set.range (ptMap (pb.fst f a)) := by
    rw [(pb.isPullback ..).range_ptMap]; exact ⟨_, e.symm⟩
  obtain ⟨v, h₁, h₂, d⟩ := eqCut hx (pb.fst f a) f (toPt X ≫ a) (pb.condition f a)
    (fun t ht => ⟨⟨(t, ()), ht⟩, rfl⟩) h
  exact ⟨_, h₁, h₂, by rw [← ptMap_comp, pb.condition, ptMap_comp,
    eq_basePt (ptMap _ v)]; rfl, d⟩

private lemma based (hx : Charted X) (x : pt G.k ⟶ X) : dimCl (bpt x) = 0 :=
  le_antisymm (((PerfectQP.pt G.p).charted.dimCl_map_le hx x _).trans
    (dimCl_eq_zero.mpr (fun y _ => (eq_basePt y).le)).le) bot_le

variable [AmpleAPI]

private lemma pq (G : Ground) (ι : Type) [Finite ι] : PerfectQP (G.meadow ι) :=
  .of_iso (asIso (G.meadowPerf ι)) ((ChartBuild.affine_qp (affSpacePt_isAffine _)
    (AffSpace.smooth_π _ ι).locallyFinitePresentation.locallyFiniteType).perfection G.p)

omit [AmpleAPI] in
private lemma fpd (G : Ground) (ι : Type) [Finite ι] :
    FibersPureDim (toPt (G.meadow ι)) (Nat.card ι) := by
  intro K hk S u v t sq
  let g := AffSpace.π (pt G.k) ι
  let p := pb.lift (u ≫ forget G ι) v (show _ ≫ g = v ≫ t from sq.w)
  have q : IsPullback u p (forget G ι) (pb.fst g t) :=
    .of_bot sq rfl (pb.isPullback ..)
  exact (AffSpace.fibersPureDim_π _ _ hk (pb.isPullback ..)).of_homeo
    (((equiv G ι).base q).isHomeomorph.homeomorph _).symm

omit [AmpleAPI] in
private lemma flat (G : Ground) (ι : Type) : Flat (toPt (G.meadow ι)) := by
  obtain ⟨A, ⟨e⟩⟩ := G.meadow_affine ι
  exact (OpenImm.of_isIso e.inv).etale.smooth.flat.comp
    ((flat_from_field (fromBase A) (Field.toIsField G.k)).comp
      (OpenImm.of_isIso (ptIso G.k).inv).etale.smooth.flat)

private lemma grow (hx : Charted X) {j : Y ⟶ G.meadow ι} (hj : OpenImm j)
    (v : (prod X Y).Pt) {x : X.Pt} (h : x ⤳ ptMap prod.fst v) :
    ∃ u, u ⤳ v ∧ ptMap prod.fst u = x ∧ dimCl u = dimCl x + Nat.card ι := by
  have hy := (pq ..).openImm hj
  have sq := (prod.isPullback X Y).flip
  have f : Flat (toPt Y) := hj.etale.smooth.flat.comp (flat G ι)
  have d : FibersPureDim (toPt Y) _ :=
    (fpd G ι).etale (pq ..).locallyFiniteExpansion hj.etale
  obtain ⟨v', hv, rfl⟩ := hx.hasDimAtlas.goingDown (f.base sq) h
  obtain ⟨u, hu, a, b⟩ := (hx.prod hy.charted).widen hx
    (hy.locallyFiniteExpansion.base sq) (d.base sq) v'
  exact ⟨u, hu.trans hv, a, b⟩

variable {Z W : Space G.k}

omit [ChartDimAPI G.k] [AmpleAPI] in
private lemma imm (hy : Charted Y)
    {f : X ⟶ Y} {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (sq : IsPullback a b f g) : Immersion (prod.lift b a) := by
  let r := pb.lift (prod.snd (X := Z) ≫ f) (prod.fst ≫ g)
    (show _ ≫ toPt Y = _ ≫ toPt Y from rfl)
  have q : IsPullback (a ≫ f) (prod.lift b a) (diagonal (toPt Y)) r := by
    refine isPullback_of_app ?_ ?_ ?_
    · exact (pb.isPullback ..).hom_ext rfl sq.w
    · intro _ _ _ _ e
      exact sq.app_ext (congrArg Prod.snd e) (congrArg Prod.fst e)
    · rintro A y ⟨z, x⟩ e
      have h := congrArg Subtype.val e
      change (y, y) = (f.app x, g.app z) at h
      obtain ⟨rfl', rfl''⟩ := Prod.mk.inj h
      obtain ⟨w, rfl, rfl⟩ := sq.exists_app x z (rfl'.symm.trans rfl'')
      exact ⟨w, rfl'.symm, rfl⟩
  exact hy.diagonal.base q

private lemma lift [Finite κ] (hz : Charted Z)
    {i : X ⟶ G.meadow ι} {j : Y ⟶ G.meadow κ} (hi : OpenImm i) (hj : OpenImm j)
    (hd : Nat.card ι = Nat.card κ)
    {f : X ⟶ Y} {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (sq : IsPullback a b f g)
    (w : W.Pt) (qf : ∀ v, v ⤳ w → dimCl v ≤ dimCl (ptMap b v))
    (z : Z.Pt) (h : z ⤳ ptMap b w) :
    ∃ v, v ⤳ w ∧ ptMap b v = z := by
  have hx := ((pq ..).openImm hi).charted
  have hy := ((pq ..).openImm hj).charted
  have hw := hx.pullback hz hy sq
  have em := imm hy sq
  have := hz.t0
  obtain ⟨u, hu, rfl, d⟩ := grow hz hi (ptMap (prod.lift b a) w)
    (x := z) (by rwa [← ptMap_comp])
  have := hj.mono
  obtain ⟨v, hv, k, d'⟩ := eqCut (hz.prod hx) (prod.lift b a) (prod.snd ≫ f ≫ j)
    (prod.fst ≫ g ≫ j) (congrArg (· ≫ j) sq.w)
    (by
      rintro A ⟨z, x⟩ e
      obtain ⟨v, rfl, rfl⟩ := sq.exists_app x z (app_injective j e)
      exact ⟨v, rfl⟩) hu
  have vw : v ⤳ w := em.pt.isInducing.specializes_iff.mp k
  rw [d, hd, hw.dimCl_immersion (hz.prod hx) em] at d'
  have d'' := ((ENat.add_le_add_iff_right (by simp)).mp d').trans (qf _ vw)
  have t := hv.map (continuous_ptMap prod.fst)
  rw [← ptMap_comp, prod.lift_fst] at t
  exact ⟨v, vw, (t.antisymm (by
    by_contra ne
    exact (Order.coheight_strictAnti (lt_of_le_not_ge (show _ ≤ ptMap b v from t) ne)
      (hz.hasDimAtlas.dimCl_lt_top _)).not_ge d'')).eq.symm⟩

public theorem api (G : Ground) [ChartDimAPI G.k] [FiniteRoot G.k] : Pruning G where
  cut hx := cut hx
  qf hx hy _ _ h := Charted.local_qf G.p hx hy (based hx _) h
  upper hx _ _ _ hf v := by
    obtain ⟨u, hu, _, d⟩ := grow hx hf v le_rfl
    exact (dimCl_le hu).trans d.le
  free hx _ _ _ hf v := by
    obtain ⟨u, hu, e, d⟩ := grow hx hf v le_rfl
    rw [Nat.card_eq_fintype_card] at d
    exact ⟨u, hu, e, d.ge⟩
  lift hi hj hd _ _ h := by
    have hx := ((pq ..).openImm hi).charted
    have hy := ((pq ..).openImm hj).charted
    obtain ⟨s, hs, mem, qf⟩ := Charted.local_qf G.p hx hy (based hx _) h
    exact ⟨_, hs, mem, fun hz _ _ _ sq w hw => lift hz hi hj hd sq w
      (fun v hv => qf hz sq v ((hv.map (continuous_ptMap _)).mem_open hs hw))⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.PruningProof
