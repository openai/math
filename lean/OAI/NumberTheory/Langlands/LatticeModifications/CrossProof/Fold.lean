module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Orient
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossProof.Moment

/-! # Packed tower orientations and the resulting correspondence -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
open AG Space chain Corr.Recipe Op

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (x y : Step n E)

local notation "PairCorr" => Corr p k [x, y] [y, x]
local notation "fst" => pair.fst p k [x, y] [y, x]
local notation "dr" => width x y false
local notation "hr" => width x y true

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]

def chair : chain p k [x, y] ⟶ chain p k [x] := left p k [x] [y]

def seat : Op (chair p k x y) :=
  (ChainOrientation.step y).base (chain.isPullback p k [x] [y]).flip

def tint : A (chain p k [x, y]) :=
  A.pull (right p k [x] [y]) (chern (singleLine p k y) 1)

omit [ChainOrientation p k n E] in
lemma hue_side [ChernAPI k] (t : Bool) :
    hue p k x y t = A.pull (pair.side p k x y t) (chern (singleLine p k y) 1) :=
  (pull_chern (singleLine_rank ..) (side_iso ..)).symm

structure Fold where
  rank : y.rank = 1
  out (t : Bool) : Stage p (outer p k x y t) (width x y t) (outerLine p k x y t)
  sub (t : Bool) : Stage p (inner p k x y t) (width x y (!t) + 1)
    ((QC.pull (showWing p k x y t)).obj (line p k x y (!t)))
  strong : (seat p k x y).Strong (1-n)
  pb : (seat p k x y).ProjLaw (tint p k x y) (dr+hr)
  pull : A.pull fst (tint p k x y) = hue p k x y false
  fstProp : BProper fst
  showProp (t : Bool) : BProper (showWing p k x y t)
  out_eq (t : Bool) : A.pull (showWing p k x y t) (hue p k x y t) =
    A.pull (inner p k x y t) (chern (outerLine p k x y t) 1)
  sub_eq (t : Bool) : A.pull (showWing p k x y t) (hue p k x y (!t)) =
    chern ((QC.pull (showWing p k x y t)).obj (line p k x y (!t))) 1
  post (t : Bool) : (slice p k x y t).post _ (Category.comp_id _) =
    hue p k x y t - hue p k x y (!t)

section

variable [ChowModelAPI k] [Grass.API] [ProjChowAPI k] [FlatAPI k] [ChernAPI k]
  [ChainOrientationLaws p k n E] [PanelNormalization p k n E] [PairProper p k n E]
  [CycleAPI k] [CarrierAPI k] [EulerAPI k]

lemma fold (hy : y.rank = 1) : Nonempty (Fold p k x y) := by
  refine ⟨{
    rank := hy
    out t := (outer_presents _ _ _ _ t hy).stage.some
    sub t := (inner_presents _ _ _ _ t hy).stage.some
    strong := ?_
    pb := ?_
    pull := ?_
    fstProp := pair.fst_proper ..
    showProp t := (wing_carries ..).proper
    out_eq t := ?_
    sub_eq t := (chern_pull (line_rank ..).isBundle _ _).symm
    post t := slice_post _ _ _ _ t hy
  }⟩
  · have lt := y.rank_le
    rw [show 1 - (n : ℤ) = -(y.dim : ℤ) by rw [Step.dim, hy, one_mul]; omega]
    exact (ChainOrientationLaws.strong y).base _
  · rw [show dr+hr = n from width_sum x y false]
    exact (step_law p k y hy).base _
  · rw [hue_side]; exact (A.pull_comp fst (right p k [x] [y]) _).symm
  · rw [hue, ← chern_pull (line_rank ..).isBundle]
    exact (pull_chern (outerLine_rank ..) (wing_iso ..)).symm

end

namespace Fold
variable {p k x y} (z : Fold p k x y) (t : Bool)

def tower : Tower (stem p k x y) (hue p k x y t) (hue p k x y (!t))
    (width x y t) (width x y (!t)) where
  Y := center p k x y t
  X := wing p k x y t
  π := outer p k x y t
  σ := inner p k x y t
  j := showWing p k x y t
  q := inner p k x y t ≫ outer p k x y t
  toStage := rfl
  toPair := route ..
  proper := z.showProp t
  α := (z.out t).a
  β := (z.sub t).a
  t := chern (outerLine p k x y t) 1
  pull := z.out_eq t
  outer := (z.out t).law
  inner := by rw [z.sub_eq]; exact (z.sub t).law

def half : PairCorr := (seat p k x y).divide rfl (z.tower t).emit

def result : PairCorr := z.half false + z.half true

include z in
lemma stem_proper : BProper (stem p k x y) := z.fstProp.comp z.pb.proper

lemma half_degree : (z.half t).HasDegree 0 := by
  have w := width_sum x y t
  have de : (z.tower t).emit.HasDegree (1-n) := by
    rw [show (1-n : ℤ) = (1 - width x y t) + (1 - ↑(width x y (!t)+1)) by omega]
    exact ((z.out t).degree.thenAs (z.sub t).degree rfl).post (route ..)
  rw [← sub_self (1-n : ℤ)]
  exact z.strong.divide_degree z.fstProp.rep rfl de

lemma combine :
    (seat p k x y).thenAs (z.half t) (show fst ≫ _ = stem .. from rfl) = (z.tower t).emit :=
  z.strong.then_divide z.fstProp.rep _ _

lemma half_ne [Nontrivial (A (chain p k [x]))] (pos : 0 < width x y t) : z.half t ≠ 0 := by
  intro eq
  apply Tower.emit_ne z.stem_proper (z.tower t) pos
  rw [← z.combine, eq, ← thenAsₗ_apply, map_zero]

lemma degree : z.result.HasDegree 0 :=
  (graded _ _).add_mem (z.half_degree false) (z.half_degree true)

lemma turn :
    z.result.thenAs (slice p k x y false) rfl = 0 ∧
    capOut (hue p k x y false - hue p k x y true) _ z.result = 0 ∧
    z.result.post fst (Category.comp_id _) = 1 := by
  refine Tower.turn z.stem_proper (z.tower false) (z.tower true) z.pb z.fstProp rfl z.pull
    z.strong ?_ _ _ (z.post false) (z.post true)
  erw [result, ← thenAsₗ_apply, map_add]
  exact congrArg₂ (·+·) (z.combine false) (z.combine true)

end Fold
end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
