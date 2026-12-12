module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkCenter
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Geo.TopSite.ProperExcision
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

/-!
# The center class in Betti cohomology

First we discharge `CenterExcision`. Then we show the shell class
calculated topologically on the center fiber, in singular cohomology,
agrees with the one calculated in constant sheaf cohomology on the
Zariski center.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M
open Topology CategoryTheory Betti

namespace Shell

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {r : ℕ} (S : Shell r X)

lemma closed_incFront : IsClosedEmbedding S.incFront :=
  S.closed_front.isClosedEmbedding_subtypeVal

lemma closed_incLast : IsClosedEmbedding S.incLast :=
  (S.closed _).isClosedEmbedding_subtypeVal

lemma closed_toLast : IsClosedEmbedding S.toLast :=
  IsClosedEmbedding.of_comp_iff S.closed_incLast |>.mp
    S.closed_seam.isClosedEmbedding_subtypeVal

private lemma excises : Excises S.toFront S.toLast S.incFront S.incLast where
  comm _ := rfl
  mono := S.closed_incFront.injective
  mono' := S.closed_toLast.injective
  pull := by
    rintro ⟨x,h⟩ ⟨y,k⟩ (e : x = y)
    subst y
    exact ⟨⟨x,k,h⟩, rfl, rfl⟩
  lifts x h := by
    have hx : x ∈ S.last := (S.union.ge (Set.mem_univ x)).resolve_left
      (fun k => h ⟨⟨x,k⟩,rfl⟩)
    exact ⟨⟨x,hx⟩, rfl, fun _ h => Subtype.ext h⟩

variable (A : Type) [AddCommGroup A]

private abbrev constSh (X : Type) [TopologicalSpace X] :=
  CxSh.const (TopSite X) (Cx.single 0 A)

private abbrev arr (f : C(X,Y)) : (constSh A Y).Arrow (constSh A X) :=
  CxSh.Arrow.const (TopSite.map f) (.id _)

private lemma bdd : (constSh A X).BoundedBelow :=
  ⟨0,fun _ => Cx.single.isGE⟩

lemma excisive_sheaf : Excisive (sheafTheory A) (fun _ => True) where
  exc T _ := by
    have sq : (arr A T.toFront).comp (arr A T.incFront) =
        (arr A T.toLast).comp (arr A T.incLast) := by
      have e : (TopSite.map T.incFront).comp (TopSite.map T.toFront) =
          (TopSite.map T.incLast).comp (TopSite.map T.toLast) :=
        TopSite.geom_ext (fun _ => rfl)
      exact congrArg (fun f => CxSh.Arrow.const f (.id (Cx.single 0 A))) e
    exact (CxSh.Arrow.proper_excision sq T.excises
      T.closed_incFront.isProperMap T.closed_toLast.isProperMap
      T.closed_incLast.isProperMap T.closed_incLast.injective.isSeparatedMap
      (bdd A) (bdd A) (bdd A) (bdd A)
      (fun _ => Cx.Hom.qiso_id) (fun _ => Cx.Hom.qiso_id)
      (fun _ _ => Cx.Hom.qiso_id)).qiso
  vacuous X _ _ _ i := by
    let h : (constSh A X).IsGE (i+1) := fun x => isEmptyElim (x : X)
    have := h.Rsections i (by omega)
    change Subsingleton ((constSh A X).Rsections.H i)
    infer_instance

abbrev good (X : TopCat.{0}) := BettiRegular X

lemma excisive_middle : Excisive (middle A) good :=
  (excisive_iff (constToMiddle A) (fun _ _ h => h.qiso_constToMiddle)).mp
    (excisive_sheaf A).of_all

lemma excisive_singular : Excisive (cochains A) good :=
  (excisive_iff (toMiddle A) (fun _ _ h => h.qiso_toMiddle)).mpr
    (excisive_middle A)

open Set

private lemma nice_preimage (f : X → Y)
    (h : ∀ i, ∃ a, IsClosed a ∧ S.face i = f ⁻¹' a)
    (g : ∀ a, IsClosed a → BettiRegular (f ⁻¹' a)) :
    S.Nice good ∧ ∃ a, IsClosed a ∧ S.seam = f ⁻¹' a := by
  obtain ⟨l, hl, el⟩ : ∃ l, IsClosed l ∧ S.last = f ⁻¹' l := h _
  obtain ⟨b, hb, eb⟩ : ∃ b, IsClosed b ∧ S.front = f ⁻¹' b := by
    choose a ha ea using h
    refine ⟨⋃ i : Fin (r+1), a i.castSucc, isClosed_iUnion_of_finite (fun _ => ha _), ?_⟩
    simp_rw [front, ea, preimage_iUnion]
  have es : S.seam = f ⁻¹' (l ∩ b) := by rw [seam, el, eb, preimage_inter]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, _, hl.inter hb, es⟩
  · exact (g _ isClosed_univ).homeomorph (Homeomorph.Set.univ _)
  · rw [eb]; exact g _ hb
  · rw [el]; exact g _ hl
  · rw [es]; exact g _ (hl.inter hb)

/-- If all faces are preimages of closed sets under some function,
and preimages of closed sets are good, then the shell splits recursively
into good pieces. -/
lemma regular_preimage (f : X → Y)
    (h : ∀ i, ∃ a, IsClosed a ∧ S.face i = f ⁻¹' a)
    (g : ∀ a, IsClosed a → BettiRegular (f ⁻¹' a)) :
    S.Regular good := by
  induction r generalizing X with
  | zero =>
    rw [regular_zero]
    exact (nice_preimage S f h g).1
  | succ r ih =>
    rw [regular_succ]
    obtain ⟨n,a,ha,ea⟩ := nice_preimage S f h g
    refine ⟨n, ih _ (f ∘ Subtype.val) (fun i => ?_) (fun b hb => ?_)⟩
    · rw [smaller_face]
      obtain ⟨b,hb,eb⟩ := h i.castSucc
      exact ⟨b,hb,by rw [eb]; rfl⟩
    · have k : BettiRegular (S.seam ∩ f ⁻¹' b : Set X) := by
        rw [ea, ← preimage_inter]
        exact g _ (ha.inter hb)
      exact k.homeomorph {
        toFun := fun x => ⟨⟨_,x.2.1⟩,x.2.2⟩
        invFun := fun y => ⟨_,y.1.2,y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      }

end Shell

theorem CenterExcision.assemblyStep : CenterExcision := ⟨Shell.excisive_sheaf⟩

local instance : CenterExcision := CenterExcision.assemblyStep

variable {ι : Type} [LinearOrder ι] [Fintype ι] {r : ℕ}

lemma CubeShell.zig {D : Cube ι ⥤ TopCat.{0}} (s : CubeShell r D)
    (hs : s.shell.Regular Shell.good)
    (x : (Cube.baseCell ι).HS D ℤ r)
    (hx : s.IsMark (Betti.cochains ℤ) (constClass Unit 1) x) :
    Cell.Zig x s.zeta :=
  (s.existsUnique_mark (Shell.excisive_middle ℤ) _ hs).unique
    (hx.post (toMiddle ℤ) (show ClassZig (constClass Unit 1) (seed ℤ) from
      classZig_const _))
    (s.isZeta.post (constToMiddle ℤ) rfl)

/-! ## Beacon -/

open AlgebraicGeometry Polynomial

/-- Regularity of the preimage of an algebraic closed set. -/
lemma regular_support_closed [AnRegular] {S : Scheme.{0}}
    (Y : SFT S) (s : S.pt ℂ) (a : Set Y.X) (ha : IsClosed a) :
    BettiRegular (Y.π.anSupport s ⁻¹' a) := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := Y.X) ⟨a,ha⟩
  let f := Y.closedImm I
  have h : Set.range f.hom = a := by
    rw [SFT.closedImm_hom, I.range_subschemeι,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  rw [← h, ← f.hom.range_an_support f.over]
  exact ((Y.closedSub I).bettiRegular s).homeomorph
    (f.hom.isClosedEmbedding_an f.over).isEmbedding.toHomeomorph

def fromAn (F : Cube ι ⥤ SFT (Sp ℚ[X])) :
    (topSites.pre (F ⋙ SFT.anFunctor qCenter)).Map (centerSites F) :=
  topSites.preMap (Functor.whiskerLeft F anCenter)

namespace Beacon

variable {F : Cube ι ⥤ SFT (Sp ℚ[X])} (b : Beacon F r)

lemma fromAn_zeta :
    (fromAn F).restrict (Cube.baseCell ι) ℤ r b.zeta = b.anShell.zeta :=
  b.anShell.restrict_zeta b.center _ (b.center.pullback_maps _)

variable [AnRegular]

omit [LinearOrder ι] [Fintype ι] in
lemma regular_anShell : b.anShell.shell.Regular Shell.good :=
  b.anShell.shell.regular_preimage ((F.obj Cube.empty).π.anSupport qCenter)
    (fun i => ⟨_,b.closed i,rfl⟩) (regular_support_closed (F.obj Cube.empty) qCenter)

lemma existsUnique_spark (A : Type) [CommRing A] :
    ∃! x : (Cube.cell F).HB qCenter A r, b.Spark x := by
  let e := onCube F (via (SFT.anFunctor qCenter) A) r
  have h := b.anShell.existsUnique_mark (Shell.excisive_singular A)
    (constClass Unit 1) b.regular_anShell
  obtain ⟨x,hx⟩ := h.exists
  obtain ⟨y,rfl⟩ := e.surjective x
  exact ⟨y,hx,fun _ hz => e.injective (h.unique hz hx)⟩

variable {b}

lemma Spark.zig_int {x : (Cube.cell F).HB qCenter ℤ r} (h : b.Spark x) :
    Cell.Zig ((Cube.baseCell ι).mapS F (SFT.anFunctor qCenter) ℤ r x)
      ((fromAn F).restrict (Cube.baseCell ι) ℤ r b.zeta) := by
  rw [fromAn_zeta]
  exact b.anShell.zig b.regular_anShell _ h

variable {A : Type} [CommRing A] {x : (Cube.cell F).HB qCenter A r}

theorem Spark.zig (h : b.Spark x) :
    Cell.Zig ((Cube.baseCell ι).mapS F (SFT.anFunctor qCenter) A r x)
      ((fromAn F).contra (Cube.baseCell ι) r (Int.castAddHom A) b.zeta) := by
  obtain ⟨z,hz⟩ := (b.existsUnique_spark ℤ).exists
  have : ((Cube.baseCell ι).map F).postS (SFT.anFunctor qCenter) r (Int.castAddHom A) z = x :=
    (b.existsUnique_spark A).unique (hz.post (Int.castRingHom A)) h
  rw [← this, Cell.mapS_postS]
  have k := hz.zig_int.post (Int.castAddHom A)
  rwa [Sites.Map.contra_restrict, Sites.Map.comp_id] at k

end Beacon

end OAI.NumberTheory.Transcendence.MumfordTate.M
