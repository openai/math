module

public import OAI.NumberTheory.Langlands.Carpet
public import OAI.NumberTheory.Langlands.MosaicEuler
public import OAI.NumberTheory.Langlands.AG.FlagExpansion
import OAI.NumberTheory.Langlands.AG.FlatExpansion
import OAI.NumberTheory.Langlands.AG.Tower
import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf

/-!
# Expansion on carpets
-/

/-!
## Coordinate points and expansion on carpets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Mosaic
open _root_.CategoryTheory AG

variable {n : ℕ} {E : Type} {w : List (Step n E)}
  {k : Type} [Field k] {X : Space k}
  (a : Mosaic w) {M : E → QC X} (s : ∀ e, Slices (M e) (Fin n))

/-- A coordinate flag in each block. -/
def carpetSection (l : a.Levels) : X ⟶ a.Carpet M where
  app x := ⟨x,fun b => (s b.val.factor).fp (l b) x⟩
  naturality φ x := congrArg (Sigma.mk _) (funext fun b => by
    have h := ((s b.val.factor).flag (l b)).naturality φ x
    exact ((flagD ..).map_eq _ _ _ rfl |>.mp h.symm).symm)

lemma carpetSection_loom (l : a.Levels) : a.carpetSection s l ≫ a.loom M = 𝟙 X := rfl

lemma carpetSection_tassel (l : a.Levels) (b : a.Block) :
    a.carpetSection s l ≫ a.tassel M b = (s b.val.factor).flag (l b) := rfl

private def stitch (b : a.Block) (l : FlagShape.Level b.val.wt (Fin n)) :
    DSpace.Strict (flagD (M b.val.factor) b.val.wt) where
  app := (s _).fp l
  map φ x := ((flagD ..).map_eq _ _ _ rfl).mp (((s _).flag l).naturality φ x).symm

variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [ProperCancel (Space k)] [FlatBasic k] [GrassChowAPI k] [GrassExpansionAPI k]
  {K : Type 1} [Field K] {φ : A X →+* K} {z : E → Fin n → K}

lemma carpet_expansion [DecidableEq a.Block] (h : ∀ e, (s e).Weight φ (z e)) :
    Op.Expansion φ (flatOp (a.loom M)) (a.carpetSection s) (a.carpetSection_loom s)
      (fun l => (a.euler z l)⁻¹) := by
  have hc (b : a.Block) : Fintype.card (Fin n) = ∑ i, b.val.wt i :=
    (Fintype.card_fin _).trans (a.total _ b.2).symm
  refine (DSpace.strictPi_expansion (s := a.stitch s)
    (c := fun b l => (levelStripe l (z b.val.factor))⁻¹)
    ?_ (fun b => (h _).flag (hc b))).2.congr (fun _ => rfl) ?_
  · intro b
    exact ⟨_, (FlagB.tower _ ((hc b) ▸ (s b.val.factor).hasRank)).flat⟩
  · intro l
    rw [Finset.prod_inv_distrib]
    rfl

end Mosaic

end OAI.NumberTheory.Langlands.LatticeModifications

end
end

/-!
## The nilradical at a carpet section
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Mosaic
open _root_.CategoryTheory AG

variable {n : ℕ} {E : Type} {w : List (Step n E)}
  {k : Type} [Field k] {X : Space k}
  (a : Mosaic w) {M : E → QC X} (s : ∀ e, Slices (M e) (Fin n))

open BK

private lemma slice_sum {N : Bund X} {ι : Type} [Fintype ι] (t : Slices N.obj ι) :
    cl N = ∑ i, cl ⟨t.line i,(t.rank i).isBundle⟩ := by
  have := QC.isIso_of_app_bijective (QC.sumLift t.proj) (fun _ x => t.bijective x)
  rw [← QC.cl_qsum_of_family t.rank]
  exact BK.iso (asIso (QC.sumLift t.proj))

variable (l : a.Levels)

/-- Indices of the nilradical line summands over a carpet section. -/
abbrev Stripes := Σ b : a.Block, {x : Fin n × Fin n //
  (l b).level x.1 < (l b).level x.2}

lemma stripes_card : Fintype.card (a.Stripes l) = a.dim :=
  Fintype.card_sigma.trans (Finset.sum_congr rfl (fun _ _ => FlagShape.Level.card_pairs _))

lemma prod_stripes {R : Type*} [CommRing R] (z : E → Fin n → R) :
    ∏ x : a.Stripes l, (z x.1.val.factor x.2.1.1 - z x.1.val.factor x.2.1.2) = a.euler z l := by
  simp only [euler,FlagShape.Level.euler,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Finset.prod_subtype
    (Finset.univ.filter (fun x : Fin n × Fin n => (l b).level x.1 < (l b).level x.2))
    (by simp) (fun x => z b.val.factor x.1 - z b.val.factor x.2)]
  rw [Finset.prod_filter, Fintype.prod_prod_type]

private lemma sum_blocks {m : ℕ} (d : Fin n → Fin m) {R : Type*} [AddCommMonoid R]
    (f : Fin n → Fin n → R) :
    ∑ i, ∑ j ∈ Finset.Ioi i, ∑ p : {p // d p = i}, ∑ q : {q // d q = j}, f p q =
      ∑ x : {x : Fin n × Fin n // d x.1 < d x.2}, f x.1.1 x.1.2 := by
  have h (i j : Fin m) :
      (∑ p : {p // d p = i}, ∑ q : {q // d q = j}, f p q) =
      ∑ p, ∑ q, if d p = i then if d q = j then f p q else 0 else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun p => d p = i)) (by simp)
      (fun p => ∑ q : {q // d q = j}, f p q), Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with t
    · rw [← Finset.sum_subtype (Finset.univ.filter (fun q => d q = j)) (by simp) (f p)]
      simp [Finset.sum_filter]
    · simp
  rw [← Finset.sum_subtype (Finset.univ.filter (fun x : Fin n × Fin n => d x.1 < d x.2)) (by simp)
    (fun x => f x.1 x.2), Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [h]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
    enter [2,p]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_eq_single (d p)]
  · simp
  · intro i hi; simp [Ne.symm hi]

/-- A constituent line. -/
def stripeLine (b : a.Block) (i : Fin n) : QC.Line X :=
  ⟨_,(s b.val.factor).rank i⟩

/-- Hom line summand. -/
def stripeHom (x : a.Stripes l) : QC.Line X :=
  ⟨QC.homObj (a.stripeLine s x.1 x.2.1.1).bund (a.stripeLine s x.1 x.2.1.2).sheaf,
    QC.HasRank.homObj (E := (a.stripeLine s x.1 x.2.1.1).bund)
      (a.stripeLine s x.1 x.2.1.1).isLine (a.stripeLine s x.1 x.2.1.2).isLine⟩

private lemma pull_hom {Y : Space k} (f : X ⟶ Y) (A B : Bund Y) :
    pull f (hom (cl A) (cl B)) = hom (pull f (cl A)) (pull f (cl B)) := by
  rw [hom_cl, pull_cl,pull_cl,pull_cl,hom_cl]; rfl

lemma pull_strand (b : a.Block) (i) :
    pull (a.carpetSection s l) (cl (a.strand M b i)) =
      ∑ p : {p // (l b).level p = i}, cl (a.stripeLine s b p).bund := by
  rw [pull_cl]
  exact slice_sum (N := (Bund.pull (a.carpetSection s l)).obj (a.strand M b i))
    ((s b.val.factor).graded (l b) i)

private lemma hom_sum {ι : Type} [Fintype ι] (f : ι → BK X) (b : BK X) :
    hom (∑ i, f i) b = ∑ i, hom (f i) b := by
  rw [map_sum]
  exact map_sum (AddMonoidHom.eval b) _ _

lemma cl_stripes :
    cl ((Bund.pull (a.carpetSection s l)).obj
      ⟨a.nilradical M, (a.hasRank_nilradical M).isBundle⟩) =
        ∑ x, cl (a.stripeHom s l x).bund := by
  rw [← pull_cl, a.cl_nilradical]
  simp_rw [map_sum, pull_hom, pull_strand, hom_sum, map_sum, hom_cl]
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun b _ => sum_blocks (l b).level
    (fun i j => cl ((a.stripeLine s b i).bund.homObj (a.stripeLine s b j).bund))

end Mosaic

end OAI.NumberTheory.Langlands.LatticeModifications

end
end
