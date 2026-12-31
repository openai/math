module

public import OAI.NumberTheory.Langlands.LatticeModifications.SextantScreen
public import OAI.NumberTheory.Langlands.AG.QC.Sec
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-!
# The sextant vector bundle measuring polygon return
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

section
omit [ZeroCast k p] [PerfectRing k p]
private lemma pi_split {R : Type} [CommRing R] {ι : Type}
    {M N : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {f : ∀ i, M i →ₗ[R] N i} (h : ∀ i, LeftSplit (f i))
    {g : (∀ i, M i) →ₗ[R] ∀ i, N i} (e : ∀ x i, g x i = f i (x i)) :
    LeftSplit g := by
  choose r hr using h
  refine ⟨LinearMap.pi fun i => (r i).comp (LinearMap.proj i),fun x => funext fun i => ?_⟩
  exact show r i (g x i) = x i by rw [e,hr]
end

def homSection {M : Bund X} {N : QC X} (f : M.obj ⟶ N) : (QC.homObj M N).Sec where
  eval x := f.appL x
  naturality {_ _ x _} φ h := (M.obj.isBC φ h).ext fun v =>
    ((M.obj.isBC φ h).mapHom_apply (N.mapL φ h) (f.appL x) v).trans
      (f.naturality φ h v).symm

namespace Mosaic

variable (p k) (a : Mosaic w)

abbrev sextant := QC.qsum (fun b : a.Block => b.val.spyglass p k)

lemma sextant_bundle : (a.sextant p k).IsBundle :=
  (QC.HasRank.qsum_of_family (fun _ => QC.HasRank.homObj (lat.film_rank _) (lat.film_rank _))).isBundle

variable [Finite E]

def heading : (a.sextant p k).Sec where
  eval x b := (b.val.horizon p k).appL x
  naturality φ h := funext fun b =>
    (homSection (M := ⟨_,(lat.film_rank _).isBundle⟩) (b.val.horizon p k)).naturality φ h

variable {p k} [PerfectRing A p] [PerfectRing B p]

lemma hits_iff_heading (x : chain p k w A) :
    a.Hits x ↔ (a.heading p k).eval x = 0 := by
  rw [hits_horizon]
  constructor
  · exact fun h => funext fun b => QC.happ_ext (congrFun (h b))
  · exact fun h b => congrArg QC.happ (congrFun h b)

omit [Finite E] in
def Low (x : chain p k w A) (t : (a.sextant p k).obj x) : Prop :=
  ∀ b : a.Block, b.val.Lay x (QC.happ (t b))

lemma low_specialize {x : chain p k w A} {y : chain p k w B}
    (φ : A ⟶ B) (hy : (chain p k w).map φ x = y)
    (hs : Function.Surjective φ.hom.toRingHom)
    (e : A) (he : IsRegular e) (hz : φ.hom.toRingHom e = 0)
    (t : (a.sextant p k).obj x) (ht : e • t = (a.heading p k).eval x) :
    a.Low y ((a.sextant p k).map φ hy t) :=
  fun b => b.val.lay_specialize φ hy hs (a.total _ b.2) e he hz (QC.happ (t b)) _
    (congrFun (congrArg QC.happ (congrFun ht b))) (QC.happ_map φ hy (t b))

variable [Grass.API]

variable (p k) in
/-- Map from frill. -/
def plumb :
    QC.qsum (a.reeds p k) ⟶ (QC.pull (a.tileChain p k)).obj (a.sextant p k) :=
  QC.qsumHom (fun b => (a.spyglass_image p k b).choose)

omit [PerfectRing A p] in
lemma plumb_split (x : a.tile p k A) : LeftSplit ((a.plumb p k).appL x) :=
  pi_split (fun b => (a.spyglass_image p k b).choose_spec.1 _ x) (fun _ _ => rfl)

lemma low_iff_plumb (x : a.tile p k A) (t : (a.sextant p k).obj x.val) :
    a.Low x.val t ↔ ∃ r, (a.plumb p k).app x r = t := by
  constructor
  · intro h
    choose r hr using fun b =>
      ((a.spyglass_image p k b).choose_spec.2 _ x (t b)).mp (h b)
    exact ⟨r,funext hr⟩
  · rintro ⟨r,rfl⟩ b
    exact ((a.spyglass_image p k b).choose_spec.2 _ x _).mpr ⟨r b,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
