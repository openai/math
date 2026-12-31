module

public import OAI.NumberTheory.Langlands.Meter.Basic
public import OAI.NumberTheory.Langlands.RankHom

/-!
# Transport of labels along homomorphisms
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  (m : Meter α S) (f : RankHom α β)

/-- Transport the cells of a label under a homomorphism. -/
def push : Meter β S where
  cell s := f (m.cell s)
  measure := ENNReal.ofReal f.scale • m.measure
  cell_empty := by simp
  cell_univ := by simp
  cell_inter hs ht := by rw [m.cell_inter hs ht, map_inf]
  cell_union hs ht := by rw [m.cell_union hs ht, map_sup]
  cell_not_meas hs := by rw [m.cell_not_meas hs, map_bot]
  measure_apply hs := by
    rw [Measure.smul_apply, smul_eq_mul, m.measure_apply hs,
      ← ENNReal.ofReal_mul f.scale_nonneg, mul_sub, ← f.rk_apply, ← f.rk_apply, map_bot]

@[simp] theorem cell_push (s : Set S) : (m.push f).cell s = f (m.cell s) := rfl

theorem measure_push : (m.push f).measure = ENNReal.ofReal f.scale • m.measure := rfl

@[simp] theorem push_id : m.push (RankHom.id α) = m := ext fun _ _ ↦ rfl

theorem push_push (g : RankHom β γ) : (m.push f).push g = m.push (g.comp f) :=
  ext fun _ _ ↦ rfl

theorem push_map (g : S → T) (hg : Measurable g) :
    (m.map g hg).push f = (m.push f).map g hg := by
  ext s hs
  rw [cell_push, cell_map _ hs, cell_map _ hs, cell_push]

@[simp] theorem push_const (x : S) : (const α x).push f = const β x := by
  classical
  ext s hs
  rw [cell_push, cell_const _ _ hs, cell_const _ _ hs]
  split <;> simp

variable {m} {n : Meter α T}

theorem Splits.push {x : α} (h : m.Splits x) : (m.push f).Splits (f x) := by
  intro s hs
  rw [cell_push, cell_push, ← map_inf, ← map_inf, ← map_sup, h s hs]

theorem Commute.push (h : m.Commute n) : (m.push f).Commute (n.push f) :=
  fun t ht ↦ (h t ht).push f

@[simp] theorem fst_push (p : Meter α (S × T)) : (p.push f).fst = p.fst.push f :=
  (push_map ..).symm

@[simp] theorem snd_push (p : Meter α (S × T)) : (p.push f).snd = p.snd.push f :=
  (push_map ..).symm

theorem Joint.push (h : m.Joint n) : (m.push f).Joint (n.push f) := by
  obtain ⟨p, rfl, rfl⟩ := h
  exact ⟨p.push f, fst_push .., snd_push ..⟩

variable {f}

theorem push_injective (hf : 0 < f.scale) : Function.Injective (push (S := S) · f) := by
  intro m n h
  exact ext fun s _ ↦ f.injective hf (congrArg (cell · s) h)

theorem splits_push_iff (hf : 0 < f.scale) {x : α} :
    (m.push f).Splits (f x) ↔ m.Splits x := by
  refine ⟨fun h s hs ↦ f.injective hf ?_, (·.push f)⟩
  rw [map_sup, map_inf, map_inf]
  exact h s hs

theorem commute_push_iff (hf : 0 < f.scale) :
    (m.push f).Commute (n.push f) ↔ m.Commute n :=
  ⟨fun h t ht ↦ (splits_push_iff hf).mp (h t ht), (·.push f)⟩

end OAI.NumberTheory.Langlands.Meter
