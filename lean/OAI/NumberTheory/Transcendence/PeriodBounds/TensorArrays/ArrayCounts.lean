module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.PolynomialSums
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ArrayOperations
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ColumnSums
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ArrayBudgets

/-!
# Array accounting

Uses polynomial bounds and volume comparison along with literal
weaving. Includes modified lines from TensorArrays.Slate and Literal;
see sources and other imports for further credits.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Matrix

variable {ι : Type} [Hot] (C : PriceSystem ι) {d : Bulk ι}

lemma Tray.swap {R : Frame ι} {p q}
    (t : Tray C.mood d R p) (u : Tray C.mood d R q)
    (h : ∀ i L, 1 ≤ L → Blend.Swap (p i) (q i) C.fire L) :
    t.lat C = u.lat C :=
  le_antisymm
    (t.le_literal C u fun _ hr => .of_forall fun i =>
      (h i _ (Real.one_le_exp (div_pos hr (C.t_pos i)).le)).1)
    (u.le_literal C t fun _ hr => .of_forall fun i =>
      (h i _ (Real.one_le_exp (div_pos hr (C.t_pos i)).le)).2)

namespace Run

variable (law : Blend.Laws) {J : Frame ι} {X Y : Band J}

omit [Hot] in
lemma block_over (M : Maps Y X) (k : ∀ i, InMats C.K (M i)) :
    InMats C.K (block M) := by
  rintro i ⟨j,x⟩ ⟨l,y⟩
  unfold block
  by_cases h : j = l
  · subst l; rw [blockDiagonal'_apply_eq]; exact k ..
  · rw [blockDiagonal'_apply_ne _ _ _ h]; exact C.K.zero_mem

namespace Row

include law

variable {p : Pages X} {q : Pages Y} {r : Pages X}
    (t : Row C.mood d p) (u : Row C.mood d q) (v : Row C.mood d r)
    (M : Maps Y X) (k : ∀ i, InMats C.K (M i))

lemma lat_merge :
    (t.merge u M k).lat C = (t.lat C).merge (u.lat C) (block M) :=
  (Tray.swap C (t.tray.merge u.tray _ (block_over C _ k)) (t.merge u M k).tray
    (fun i _ h => (law.weaves _ _ _ _ _ _ h).merge (M i))).symm.trans
      (t.tray.lat_merge C u.tray _ (block_over C _ k))

lemma lat_guardAlong :
    (t.guardAlong u M k).lat C = (t.lat C).guardAlong (u.lat C) (block M) :=
  (Tray.swap C (t.tray.guardAlong u.tray _ (block_over C _ k)) (t.guardAlong u M k).tray
    (fun i _ h => (law.weaves _ _ _ _ _ _ h).guardAlong (M i))).symm.trans
      (t.tray.lat_guardAlong C u.tray _ (block_over C _ k))

lemma lat_join :
    (t.merge v 1 (fun _ => .one)).lat C = t.lat C ⊔ v.lat C := by
  have e : block (1 : Maps X X) = 1 := funext fun _ => blockDiagonal'_one
  rw [lat_merge C law t v 1 (fun _ => .one), e, AmbientLattice.merge_one]

include k in
lemma loss (a b) (ha : Calm C.toChargeScale (Run.merge p q M) a) (hb : Calm C.toChargeScale q b) :
    vol ((t.lat C).merge (u.lat C) (block M)) - vol (u.lat C) =
      sumLoss C d p q M a b := by
  rw [← lat_merge C law _ _ _ k, (t.merge u M k).sumWeight C a ha,
    u.sumWeight C b hb, ← trim_sub]
  exact congrArg (trim _) (funext fun _ => (sub_div ..).symm)

lemma gaps (a b) (ha : Calm C.toChargeScale (join p r) a) (hb : Calm C.toChargeScale r b) :
    gap (t.lat C) (v.lat C) = sumLoss C d p r 1 a b := by
  rw [← t.loss C law v 1 (fun _ => .one) a b ha hb,
    ← lat_merge C law t v 1 (fun _ => .one), lat_join C law]
  rfl

end Row

lemma vol_copies {R : Frame ι} {p} (t : Tray C.mood d R p) (J : Reg ι)
    (hj : C.Polyn (fun i => Fintype.card (J i))) :
    vol ((t.copies J hj).lat C) = vol (t.lat C) := by
  rw [(t.copies J hj).sumWeight C _ (t.copies J hj).calm_std, t.vol_rad C _ t.clay.std.rad]
  refine congrArg (trim _) (funext fun i => ?_)
  change (∑ _ : J i, (p i).weight _ (p i).clay.std) / (d i * (Fintype.card (J i) : ℝ)) = _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm (d i),
    mul_div_mul_left _ _ (by positivity : (Fintype.card (J i) : ℝ) ≠ 0)]

include law in
lemma gap_copies {R : Frame ι} {p q} (t : Tray C.mood d R p) (u : Tray C.mood d R q)
    (J : Reg ι) (hj : C.Polyn (fun i => Fintype.card (J i))) :
    gap ((t.copies J hj).lat C) ((u.copies J hj).lat C) = gap (t.lat C) (u.lat C) := by
  rw [gap, gap, ← Row.lat_join C law, ← t.lat_join, vol_copies C u J hj]
  exact congrArg (· - _) (vol_copies C (t.join u) J hj)

include law in
lemma account {p : Pages X} (t : Row C.mood d p) : Account C d J X p t where
  std_ok := t.calm_std
  weight := t.sumWeight C
  via_merge _ _ u _ k := ⟨t.merge u _ k,t.lat_merge C law u _ k⟩
  via_guard _ _ u _ k := ⟨t.guardAlong u _ k,t.lat_guardAlong C law u _ k⟩
  loss _ _ := t.loss C law
  gaps _ := t.gaps C law
  difference _ u a b ha hb _ _ _ _ _ _ := (vol_sub_le_gap ..).trans
    ((AmbientLattice.gap_pull ..).trans ((AmbientLattice.gap_push ..).trans_eq (t.gaps C law u a b ha hb)))

omit [Hot] in
lemma capacities (m : ValuedScale ι) : Capacities m d where
  storage _ _ _ := {
    row := Row.of_funded
    localize := Row.component
    subarray := Row.subarray
    sum _ _ := funded_sum }
  copies _ _ J _ _ hm hj h := h.copies J hm hj

end Run

open Run

public theorem Run.ArrayLaw.of_prerequisites (law : Blend.Laws) : ArrayLaw where
  estimates _ _ _ := ⟨fun _ h _ _ => entropy_total h⟩
  capacities _ m _ := Run.capacities m
  hot := inferInstance
  books _ C _ := {
    account _ _ _ := account C law
    light _ := Tray.vol_rad C
    repeat_gap _ _ _ t u J hj := ⟨t.copies J hj,u.copies J hj,gap_copies C law t u J hj⟩ }

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
