module

public import OAI.NumberTheory.Langlands.MeterScoreGrid
public import OAI.NumberTheory.Langlands.Biscore.BiscoreTensor

/-!
# Real meters correspond to biscores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {α : Type*} [CompleteLattice α] [Ranked α] [CutOK α]
  {β : Type*} [CompleteLattice β] [Ranked β] [CutOK β]
  {γ : Type*} [CompleteLattice γ] [Ranked γ] [CutOK γ]

namespace Meter

variable (m n : Meter α ℝ)

def biscore : Biscore α := ⟨m.score, m.negScore, m.score_add_negScore⟩

@[simp] theorem pos_biscore : m.biscore.pos = m.score := rfl
@[simp] theorem neg_biscore : m.biscore.neg = m.negScore := rfl

theorem biscore_bijective : Function.Bijective (biscore (α := α)) := by
  constructor
  · intro m n h
    exact ext_score (congrArg Biscore.pos h) (congrArg Biscore.neg h)
  · intro P
    obtain ⟨m,h,k⟩ := exists_score P.opp
    exact ⟨m, Biscore.ext h k⟩

@[simp] theorem biscore_splits (x) : m.biscore.Splits x ↔ m.Splits x :=
  (splits_score_iff m).symm

@[simp] theorem biscore_comm : m.biscore.Comm n.biscore ↔ m.Commute n := by
  constructor
  · intro h
    let := Ranked.metricSpace α
    refine fun s _ ↦ n.all_cell_of_generateFrom (borel_eq_generateFrom_Ici ℝ).symm
      m.Splits m.isClosed_splits m.splits_bot m.splits_top Splits.sup Splits.inf ?_ s
    rintro _ ⟨t,rfl⟩
    exact ⟨by simpa using h.1 t, by simpa using h.2.gt (-t)⟩
  · intro h
    constructor <;> intro t <;> simpa using h.splits_cell _

theorem biscore_push (F : RankHom α β) : (m.push F).biscore = m.biscore.push F :=
  Biscore.ext (m.score_push F) (m.negScore_push F)

theorem biscore_neg : (m.map _ measurable_neg).biscore = -m.biscore := by
  refine Biscore.ext rfl ?_
  simp [negScore, map_map]

theorem biscore_scale {a : ℝ} (ha : 0 ≤ a) :
    (m.map (a * ·) (measurable_const.mul measurable_id)).biscore = m.biscore.scale a :=
  Biscore.ext (m.score_map_scale ha) (m.negScore_map_scale ha)

theorem biscore_tensor (n : Meter β ℝ) (T : IndepPair α β γ) :
    ((m.tensor n T).map _ measurable_add).biscore = m.biscore.tensor T n.biscore :=
  Biscore.ext (score_tensor_add ..) (negScore_tensor_add ..)

end Meter

namespace Biscore

variable (P Q : Biscore α)

def meter : Meter α ℝ :=
  (Meter.biscore_bijective.2 P).choose

@[simp] theorem biscore_meter : P.meter.biscore = P :=
  (Meter.biscore_bijective.2 P).choose_spec

@[simp] theorem meter_biscore (m : Meter α ℝ) : m.biscore.meter = m :=
  Meter.biscore_bijective.1 (biscore_meter _)

@[simp] theorem score_meter : P.meter.score = P.pos :=
  congrArg pos P.biscore_meter

@[simp] theorem negScore_meter : P.meter.negScore = P.neg :=
  congrArg neg P.biscore_meter

@[simp] theorem meter_splits (x) : P.meter.Splits x ↔ P.Splits x := by
  rw [← Meter.biscore_splits, biscore_meter]

@[simp] theorem meter_commute : P.meter.Commute Q.meter ↔ P.Comm Q := by
  rw [← Meter.biscore_comm, biscore_meter, biscore_meter]

theorem meter_push (F : RankHom α β) : (P.push F).meter = P.meter.push F := by
  apply Meter.biscore_bijective.1
  rw [Meter.biscore_push, biscore_meter, biscore_meter]

theorem meter_flip : (-P).meter = P.meter.map _ measurable_neg := by
  apply Meter.biscore_bijective.1
  rw [Meter.biscore_neg, biscore_meter, biscore_meter]

theorem meter_scale {a : ℝ} (ha : 0 ≤ a) :
    (P.scale a).meter = P.meter.map (a * ·) (measurable_const.mul measurable_id) := by
  apply Meter.biscore_bijective.1
  rw [Meter.biscore_scale _ ha, biscore_meter, biscore_meter]

theorem meter_tensor (T : IndepPair α β γ) (Q : Biscore β) :
    (P.tensor T Q).meter = (P.meter.tensor Q.meter T).map _ measurable_add := by
  apply Meter.biscore_bijective.1
  rw [Meter.biscore_tensor, biscore_meter, biscore_meter, biscore_meter]

end Biscore

end OAI.NumberTheory.Langlands
