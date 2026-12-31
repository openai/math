module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI

import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
import OAI.NumberTheory.Langlands.MeadowIso
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Valid.Capillary
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! # Smoothness and dimension of the matrix and parameter spaces -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

namespace Grounds

variable {k : Type} [Field k] [ChartDimAPI k] {X Y : Space k}

structure Green (X : Space k) (d : ℕ) : Prop where
  charted : Charted X
  normal : NormalP X
  pure : PureDim X d


variable {d : ℕ} {f : X ⟶ Y}

lemma Green.etale (hy : Green Y d) (hf : Etale f) (hx : Charted X) : Green X d where
  charted := hx
  normal := hy.normal.etale hf
  pure x h := by
    rw [← hx.dimCl_etale hy.charted hf]
    exact hy.pure _ ((hx.min_etale hy.charted hf x).mpr h)

lemma Green.of_cover (hx : Green X d) (hf : Etale f)
    (hs : Function.Surjective (ptMap f)) (hy : Charted Y) : Green Y d where
  charted := hy
  normal y := by
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨A,i,a,b,hi,u,rfl⟩ := hx.normal x
    exact ⟨A,i ≫ f,a,b,hi.comp hf,u,ptMap_comp ..⟩
  pure y h := by
    obtain ⟨x,rfl⟩ := hs y
    rw [hx.charted.dimCl_etale hy hf]
    exact hx.pure _ ((hx.charted.min_etale hy hf x).mp h)

lemma Green.along (hy : Green Y d) (hx : Charted X)
    (h : ∀ ⦃U : Space k⦄ ⦃u : U ⟶ X⦄, PQPChart u → Etale (u ≫ f)) : Green X d := by
  obtain ⟨U,u,hu,hs⟩ := hx.atlas
  exact (hy.etale (h hu) hu.charted).of_cover hu.etale hs hx

lemma Green.dim (hx : Green X d) : DimLE X d := by
  have := hx.charted.quasiSober
  simpa [DimLE] using hx.pure.dim_le

lemma Green.dense (hx : Green X d) (hy : Green Y (d+1)) (f : X ⟶ Y) :
    Dense (Set.range (ptMap f))ᶜ := by
  have := hx.charted.quasiSober
  have := hy.charted.quasiSober
  intro y
  obtain ⟨v,hv,e⟩ := pt_exists_isMin y
  refine (pt_le_iff.mp e) _ ⟨isClosed_closure, Set.singleton_subset_iff.mpr (subset_closure ?_)⟩
  rintro ⟨x,rfl⟩
  have h := (hx.charted.dimCl_map_le hy.charted f x).trans (hx.pure.dimCl_le x)
  rw [hy.pure _ hv] at h
  exact Nat.not_succ_le_self _ (by exact_mod_cast h)


omit [ChartDimAPI k]
lemma snd_open (hf : OpenImm f) (Z : Space k) :
    OpenImm (prod.map (𝟙 Z) f) := by
  refine hf.base (a := prod.snd) (c := prod.snd) (isPullback_of_app rfl ?_ ?_)
  · intro A _ _ h e
    have t := congrArg Prod.fst e
    exact Prod.ext t h
  · intro A x y e
    exact ⟨(y.1,x),rfl,Prod.ext rfl e⟩

lemma flat_over_field (X : Space k) [IsScheme X] : Flat (toPt X) := by
  -- As in AG.ChowBuild.PointRR.
  have h : Flat (toPt X ≫ (ptIso k).hom) :=
    Locally.of_onCharts (fun A _ _ => by
      change (algebraMap k A).Flat
      rw [RingHom.flat_algebraMap_iff]
      infer_instance)
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using!
    h.comp ((OpenImm.of_isIso (ptIso k).inv).locally _)

end Grounds

namespace Ground
open Grounds
variable (G : Ground) (ι : Type)

def lineUnit : G.line ≅ G.meadow Unit where
  hom := ⟨fun x _ => x,fun _ _ => rfl⟩
  inv := ⟨fun x => x (),fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

def linePlus : G.line ×ₛ G.meadow ι ≅ G.meadow (Option ι) where
  hom := ⟨fun x o => o.elim x.1 x.2,fun _ _ => funext (fun | none | some _ => rfl)⟩
  inv := ⟨fun x => (x none,x ∘ some),fun _ _ => rfl⟩
  hom_inv_id := rfl
  inv_hom_id := hom_ext fun _ _ => funext (fun | none | some _ => rfl)

variable [Fintype ι] [CourtyardAPI G.k]

lemma perf_sm : Smooth (toPt (G.unitFlat ι)) :=
  (CourtyardAPI.layout (OpenImm.of_isIso (𝟙 _))).2.1

lemma perf_pqp : PerfectQP ((G.unitFlat ι).perfection G.p) :=
  (CourtyardAPI.layout (OpenImm.of_isIso (𝟙 _))).1.perfection _

public lemma meadow_pqp : PerfectQP (G.meadow ι) :=
  .of_iso (asIso (G.meadowPerf ι)) (G.perf_pqp ι)

public lemma line_pqp : PerfectQP G.line :=
  .of_iso G.lineUnit (G.meadow_pqp _)

lemma meadow_green [ChartDimAPI G.k] [ChartedNormalizationAPI G.k] :
    Green (G.meadow ι) (Fintype.card ι) := by
  let X := G.unitFlat ι
  have : IsScheme X := (affSpacePt_isAffine _).scheme
  have h : Green (X.perfection G.p) (Fintype.card ι) :=
    ⟨(G.perf_pqp ι).charted, ((NormalP.pt _).smooth (G.perf_sm ι)).perfection _,
      (CourtyardAPI.layout (OpenImm.of_isIso (𝟙 _))).2.2.of_homeo
        (PerfectEquiv.proj G.p X).isHomeomorph.homeomorph.symm⟩
  exact h.etale (OpenImm.of_isIso (G.meadowPerf ι)).etale (G.meadow_pqp _).charted

end Ground

variable {R : Roster}
open Grounds

namespace Shape
variable (S : Shape R) (l : ℕ)

def lay : S.atlas l ⟶ R.meadow (S.Full l) :=
  S.script l ≫ (S.glyph l).perfection R.p ≫ inv (R.meadowPerf _)

lemma lay_open : OpenImm (S.lay l) :=
  (OpenImm.of_isIso _).comp (((S.glyph_open l).perfection R.p).comp (.of_isIso _))

variable [CourtyardAPI R.k] [ChartDimAPI R.k] [ChartedNormalizationAPI R.k]

lemma green : Green (S.atlas l) (Fintype.card (S.Full l)) :=
  (R.meadow_green _).etale (S.lay_open l).etale (S.atlas_pqp l).charted

lemma green_total : Green (R.line ×ₛ S.atlas l) (Fintype.card (S.Full l) + 1) := by
  rw [← Fintype.card_option]
  exact (R.meadow_green _).etale
    ((snd_open (S.lay_open l) _).comp (.of_isIso (R.linePlus _).hom)).etale
    (R.line_pqp.prod (S.atlas_pqp l)).charted

end Shape

variable [CourtyardAPI R.k] [ChartDimAPI R.k] [ChartedNormalizationAPI R.k]
  (S : Shape R)

lemma inhabited_land [MiniEtaleAPI R.k] {O : Layer S} (h : O.Valid) : O.Habit := by
  have e : Fintype.card (S.Full O.level) = O.raw :=
    Int.ofNat_inj.mp ((S.overhead_dim _).symm.trans O.overhead_eq)
  have j := S.green_total O.level
  have k := S.green O.level
  rw [e] at j k
  obtain ⟨c,m⟩ := h.tiny_sp R.line_pqp (S.atlas_pqp _)
  have x := j.along h.charted h.etale
  have y := k.along (f := O.spBase) c (fun _ _ hu => (m hu).etale)
  refine ⟨O.sp_closed R.line_pqp,O.sp_range,x.normal,x.pure,
    by simpa using x.dim,?_,c,y.normal,y.pure,y.dim⟩
  simpa [O.sp_range] using y.dense x O.spIncl

omit [ChartedNormalizationAPI R.k] in
lemma fieldTent_flat (X : Space R.k) (l : ℕ) :
    Flat (prod.fst : X ×ₛ S.fieldTent l ⟶ X) := by
  have p : PerfectQP (S.fieldTent l) := R.perf_pqp _
  have := p.qcSepScheme
  exact (flat_over_field (S.fieldTent l)).base (prod.isPullback ..).flip


public theorem soundings [MiniEtaleAPI R.k] : LandAPI S where
  habit := inhabited_land S
  fresh := Reframe.fresh
  flat {X q l} _ := by
    change Flat (Reframe.plot l q ≫ prod.fst)
    exact (Reframe.plot_open ..).etale.smooth.flat.comp (fieldTent_flat ..)
  normal {X q l} _ hx n :=
    (n.prod_smooth R.p hx (R.perf_sm _)).etale (Reframe.plot_open l q).etale
  wind {X} hx := by
    have m := snd_open (.of_isIso (R.meadowPerf S.Panel)) X
    exact ⟨hx.prod (R.meadow_pqp _).charted,
      ((Breeze.of_openImm m).comp (.perfect_affine ..)).isOpenMap,
      fun n => (n.prod_smooth R.p hx (R.perf_sm _)).etale m.etale⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
