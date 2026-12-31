module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungScale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungComplete
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungReflect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungInverse
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungAllPoints
import OAI.NumberTheory.Langlands.BaseBasic
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Wires at level satisfy laws -/


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}


private theorem weak {X Y : B.R.N} (i : Mor X Y) :
    (s L).Clear (B.R.nWeak.map i) :=
  (clear_iff ..).mpr (Bundle.integral_map _ _ i)


variable [Stations L] [Dial.Normal L] [Spot B.R]

private theorem combo (X Y Z : B.R.NG) :
    (s L).Combo (s L) (s L) (fun (f : Mor X Y) (g : Mor Y Z) => f ≫ₐ g) where
  rat := rat_seq
  rank_left f g := (len _).rk_seq_le_left (B.R.ng.map f) (B.R.ng.map g)
  rank_right f g := (len _).rk_seq_le_right (B.R.ng.map f) (B.R.ng.map g)
  height := height_seq
  depth p := depth_seq p
  tr z := tr_seq z
  tan := tan_seq
  q_left t _ _ h k := (q_seq h k t).1
  q_right t _ _ h k := (q_seq h k t).2


omit [Dial.Normal L] in
private theorem pair {V} (f : Mor X Y) (g : Mor Z V) :
    (s L).TensorPair (s L) (s L) f g (f ⊗ₐ g) where
  rank := rk_tensor_map (B.R.ng.map f) (B.R.ng.map g)
  depth _ h k := depth_tensor h k
  q h k ht hu := q_tensor h k ht hu

variable [ResolutionAPI false]

omit [Dial.Normal L] in
private theorem whisker [FormScales B.R] [L.D.sub.sys.Attained]
    (X Y Z : B.R.NG) (hz : 0 < room L Z) :
    (s L).Pres (s L) (room L Z) (fun f : Mor X Y => f ▷ₐ Z) where
  pos := hz
  rank f := (pair L f (aid Z)).rank
  rat_iff := ⟨reflect L _ Z ((space L Z) ▸ hz),fun h => rat_wr' h _⟩
  height h := height_wr h Z
  depth p _ h := depth_wr h hz p
  tr z _ h := tr_wr z h Z
  tan h := tan_wr h Z
  q t _ h := q_wr h t Z


variable [T.WireTransition] [L.CompactLaws] [SlopeKit B.R]
variable (co : L.D.IsContinuous) (sc : L.D.ScalesDegree)
include co sc


private theorem laws (X Y : B.R.NG) : (s L (X := X) (Y := Y)).Laws where
  rank_nonneg f := (len _).rk_nonneg (B.R.ng.map f)
  rank_eq_zero := zero_rank L _
  rank_neg f := (len _).rk_neg (B.R.ng.map f)
  rank_add f g := (len _).rk_add_le (B.R.ng.map f) (B.R.ng.map g)
  clear_zero := clear_zero L
  rat_neg := rat_neg
  rat_add := rat_add
  height_nonneg := height_nonneg
  height_neg := height_neg
  height_add := height_add
  depth_zero := depth_zero
  depth_neg p := depth_neg p
  depth_add p := depth_add p
  clear_strict := clear_strict
  tan_clear p := tan_clear p
  clear_tan := clear_tan
  tan_add := tan_add
  rank_tan := rank_tan
  q_nonneg t _ h := q_nonneg h t
  q_mono h k := q_mono _ h.rat k
  q_le t _ h := q_le h.rat _ t
  q_neg t _ h := q_neg h t
  q_add t _ _ h k := q_add h k t
  q_zero_iff h ht := q_eq_zero h ht
  q_of_nonpos h ht := q_of_nonpos h.rat ht
  rat_tr z := rat_tr z
  rank_tr z := rank_tr z
  height_tr z := height_tr sc z
  depth_tr p z _ h := (scale_tr p z h).2
  tr_one := tr_one
  tr_mul z w := tr_mul z w
  tr_add z := tr_add z
  tr_clear z := tr_clear z
  tan_tr p z := tan_tr p z
  q_tr p z t _ h := (scale_tr p z h.rat).1 t
  tendsto_tr := tendsto_tr co
  continuous_q0 h := continuous_q0 h.rat
  continuous_q h := continuous_q h.rat


variable [Coherent B.R] [L.D.sub.sys.Attained] [FormScales B.R]

public theorem wire : L.wires.Laws where
  scores := laws L co sc _ _
  seq := combo ..
  whisker := whisker L _ _
  tensorPair := pair L
  inverse := inverse L
  rank_full := full
  size_bip X Y := by
    change room L (bip X Y) = room L X + room L Y
    rw [space,space,space]
    exact (len _).bip (B.R.ng X) (B.R.ng Y)
  size_unit := (space L _).trans B.R.rank_unit
  rank_map f g := (len _).rk_map (B.R.ng.map f) (B.R.ng.map g)
  clear_aid := clear_id L
  clear_inl X Y := (clear_iff L _).mpr
    ⟨_, Bundle.map_inl (B.R.ofNG X) (B.R.ofNG Y)⟩
  clear_inr X Y := (clear_iff L _).mpr
    ⟨_, Bundle.map_inr (B.R.ofNG X) (B.R.ofNG Y)⟩
  clear_fst X Y := (clear_iff L _).mpr
    ⟨_, Bundle.map_fst (B.R.ofNG X) (B.R.ofNG Y)⟩
  clear_snd X Y := (clear_iff L _).mpr
    ⟨_, Bundle.map_snd (B.R.ofNG X) (B.R.ofNG Y)⟩
  clear_tAssoc X Y Z := (clear_iff L _).mpr
    ⟨_, Bundle.map_tAssoc_hom (B.R.ofNG X) (B.R.ofNG Y) (B.R.ofNG Z)⟩
  clear_tBraid X Y := (clear_iff L _).mpr
    ⟨_, Bundle.map_tBraid_hom (B.R.ofNG X) (B.R.ofNG Y)⟩
  clear_tLUnit X := (clear_iff L _).mpr
    ⟨_, Bundle.map_tLUnit_hom (B.R.ofNG X)⟩
  clear_tRUnit X := (clear_iff L _).mpr
    ⟨_, Bundle.map_tRUnit_hom (B.R.ofNG X)⟩
  clear_scalar a X := by
    have k := weak L (tScalar (B.R.scalarsN a) X)
    erw [B.R.nWeakT.map_tScalar] at k
    exact k
  scalar_one := B.R.scalarNG_one
  scalar_mul := B.R.scalarNG_mul
  scalar_add := B.R.scalarNG_add
  scalar_nat _ _ := tScalar_nat ..
  scalar_whisker _ _ _ := (tScalar_tensor_left ..).symm
  complete_height := complete_height L
  closed_strictAt _ _ _ := closed _

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
