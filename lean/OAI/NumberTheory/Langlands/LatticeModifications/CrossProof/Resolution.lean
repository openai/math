module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Theorem
public import OAI.NumberTheory.Langlands.LatticeModifications.TwoTerms
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossWind
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Empty
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Lift
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.SetDictionary
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.ClosureSupport
import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Locate
import OAI.NumberTheory.Langlands.AG.Locus
import OAI.NumberTheory.Langlands.AG.Rep
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Two-term loci and multiplicities; dimension certificate
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space chain Corr.Recipe

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {x y : Step n E}

variable (p k x y) in
def outsideSet : Set (chain p k [x,y]).Pt := (Set.range (ptMap (inc p k x y false)))ᶜ

local notation "U" => outsideSet p k x y
local notation "pr" => pair.fst p k [x,y] [y,x]

lemma nonreturn [Grass.API] (hx : x.rank = 1) (hy : y.rank = 1)
    (hf : x.factor = y.factor) (hd : x.down ≠ y.down) : Nonreturn U := by
  have h : ClosedImm (inc p k x y false) := center_closed
  refine ⟨h.pt.isClosed_range.isOpen_compl, ?_, (away_iso p k x y hy).1⟩
  intro K _ _ _ _ a
  apply not_congr
  rw [← return_center hx hy hf hd]
  refine ⟨fun r => ?_, fun r => ⟨point ⟨a,r⟩ ⊥, rfl⟩⟩
  obtain ⟨w,e⟩ := (h.perfect_locus p rfl _).2 ⟨a,fun q => Subsingleton.elim (⊥ : PrimeSpectrum K) q ▸ r⟩
  exact (show w.val = a from congrArg Subtype.val e) ▸ w.2

omit [Finite E] in
lemma second_locus : ptMap pr ⁻¹' Uᶜ = shape p k x y false := by
  rw [outsideSet, compl_compl]
  exact (wing_pb p k x y false).range_ptMap.symm

lemma graph [Grass.API] (hx : x.rank = 1) (hy : y.rank = 1)
    (hf : x.factor = y.factor) (hd : x.down ≠ y.down) :
    GraphLocus U (shape p k x y true) := by
  intro B P z m g s
  rw [← compl_compl U, Set.preimage_compl, second_locus]
  have t := pb.isPullback (src p k [x]) g
  have w : (z ≫ stem p k x y) ≫ src .. = m ≫ g := s.w
  apply shape_closure hx hy hf hd (z := z) (m := t.lift _ _ w)
    (g := pb.fst ..)
  exact .of_bot (by rw [t.lift_snd]; exact s) (t.lift_fst ..).symm t

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
    [ChainOrientationLaws p k n E]

lemma Fold.wing_supported [CycleAPI k] (z : Fold p k x y) (t : Bool) :
    Supported (z.half t) (shape p k x y t) := by
  obtain ⟨α,dα,-,ha⟩ := z.payload t
  let j : wing p k x y t ⟶ locus (shape p k x y t) := locus.lift (showWing ..) (fun a => ⟨a,rfl⟩)
  have pj : BProper j := .of_comp_mono (g := locus.incl _) (z.showProp t)
  refine ⟨shape_closed _, α.post j rfl, dα.post _, ?_⟩
  erw [ha, Op.post_post α pj (locus.proper (shape_closed _))
      (z.fstProp.rep.comp (chain.src_proper ..).rep) _ _ rfl]
  rfl

lemma Fold.source_mass (z : Fold p k x y) (h : 0 < width x y true) :
    SourceMass (z.half true) := by
  rw [SourceMass, Corr.rel, Op.thenAsₗ_apply,
    ← Op.thenAs_post _ _ (src_proper ..).rep z.fstProp (.id _)
      (Category.comp_id _) (Category.id_comp _) rfl rfl, z.r_post h]
  exact Op.thenAs_unit _ (src_proper ..).rep

lemma Fold.wind (z : Fold p k x y) :
    Op.Wind (pr ≫ src ..) (wordDim [x,y]) := by
  classical
  intro a
  obtain ⟨t,w,rfl⟩ : ∃ t, a ∈ shape p k x y t :=
    if h : a ∈ shape p k x y false then ⟨_,h⟩ else ⟨_,shape_cover z.rank h⟩
  obtain ⟨α,-,s,-⟩ := z.payload t
  exact ⟨_,_,α,s (width_pos z.rank w), w,rfl⟩

variable [ChowModelAPI k] [Grass.API] [ProjChowAPI k] [FlatAPI k] [ChernAPI k]
  [PanelNormalization p k n E] [PairProper p k n E]
  [CycleAPI k] [CarrierAPI k] [EulerAPI k]

omit [PairProper p k n E] [CarrierAPI k] [EulerAPI k] in
open Op in
lemma Fold.first_mass (z : Fold p k x y) (hp : 0 < width x y false) :
    FirstMass (z.half false) := by
  have law := (step_law p k y z.rank).base (pb.isPullback (src p k [x]) _).flip
  let q := bothFirst p k x y
  have e : q ≫ pb.fst .. = stem p k x y := rfl
  have bq : BProper q := .of_comp (e.symm ▸ z.stem_proper) law.proper.rep
  refine ⟨bq, ?_⟩
  erw [z.join_rel, ← thenAs_post _ _ (src_proper ..).rep bq law.proper.rep e rfl rfl rfl]
  suffices (z.tower false).emit.post q e = (ChainOrientation.step y).base (pb.isPullback _ _).flip from
    congrArg (fun a => (ChainOrientation.step x).thenAs a rfl) this
  refine (law.ops (.id _) (Category.comp_id _)).detect ?_
  intro i hi
  change integral _ _ = integral _ _
  rw [integral_post _ law.proper bq, map_pow, ← A.pull_comp, integral_pb law hi,
    show q ≫ pb.snd .. = pair.side p k x y true from rfl, ← hue_side]
  -- Reverse tower order: power moments for summed class, R contributes zero.
  have skinny := Tower.skinny z.stem_proper (z.tower true) i 0 (Nat.zero_le _)
  rw [pow_zero, mul_one, ite_eq_right (show 0 ≠ width x y (!true) from hp.ne)] at skinny
  have v := Tower.vanish z.stem_proper (z.tower true) (z.tower false)
    _ _ (z.post true) (z.post false)
  have h := Tower.unit_moment z.stem_proper (z.tower true) (z.tower false) (by
    erw [← z.post, ← forget z.stem_proper (z.tower true).proper _ _ (z.tower true).toPair,
      v, ← postₗ_apply, map_zero]) i (by rwa [width_sum])
  rwa [integral_add, skinny, zero_add, width_sum] at h

variable (p k n E)

public theorem wind : CrossWind p k n E :=
  ⟨fun _ hy => (fold _ _ _ _ hy).some.wind⟩

variable [CorrMatrix p k n E] [MatrixFormula p k n E] [Fix.Ratio.Ledger p k n E]
  [CorrMatrixLaws p k n E] [Crossing p k n E] [CrossingLaws p k n E]

public theorem twoTerms : TwoTerms p k n E where
  equal x hx := by
    have := awake (p := p) (k := k) hx
    obtain ⟨z,e⟩ := exhibits p k n E hx hx
    have w := (Fold.widths hx (y := x) rfl).2
    rw [h, ite_eq_left rfl] at w
    rw [e, ← z.diagonal]
    refine ⟨_, _, z.splits hx rfl, ?_, z.wing_supported false,
      fun _ => z.first_mass (by omega), fun _ => z.half_zero (by omega)⟩
    intro K _ _ _ _ a
    exact (shape_field false a).trans (plane_support hx _)
  opposite x y hx hy hf hd := by
    have := awake (p := p) (k := k) hx
    obtain ⟨z,e⟩ := exhibits p k n E hx hy
    have w := Fold.widths hx hf
    rw [h, ite_eq_right hd] at w
    have := x.rank_pos.trans_le x.rank_le
    rw [e]
    refine ⟨_,_,_,_,z.splits hx hf, nonreturn hx hy hf hd, graph hx hy hf hd,
      z.wing_supported true, ?_, fun _ => z.source_mass (by omega),
      fun _ => z.half_zero (by omega), z.first_mass (by omega)⟩
    rw [second_locus]
    exact z.wing_supported false

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
