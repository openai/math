module

public import OAI.NumberTheory.Langlands.LatticeModifications.Last
public import OAI.NumberTheory.Langlands.LatticeModifications.Ahead

/-! ## One-leg recut -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Rotate
open Classical

lemma ahead {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {θ : Equiv.Perm S.Emb} {z : S.Leg} {a b : S.QuakeShape} {s t}
    (h : Rotate θ z a s b t) {m} (ha : a.order s = m ++ [z]) :
    h.wheel.Ahead (m.map a.step) [a.step z] := by
  obtain ⟨m',ha',hb⟩ := h.order
  obtain rfl : m = m' := List.append_cancel_right (ha.symm.trans ha')
  have eb : (b.arr t).order = _ := hb
  have hz : z ∉ m := (List.nodup_cons.mp (eb ▸ (b.arr t).nodup)).1
  constructor
  · change (a.order s).map a.step = _
    simp [ha]
  · change (b.order t).map b.step = _
    simp only [hb,List.map_cons,h.step_i]
    have e : m.map b.step = m.map a.step :=
      List.map_congr_left fun j hj => h.step_leg j (by rintro rfl; contradiction)
    rw [e]
    rfl
  · intro i
    obtain ⟨j,rfl⟩ := (a.arr s).legEquiv.symm.surjective i
    simp only [wheel,legMate_name,lap, Equiv.apply_symm_apply,List.length_map,
      ← Arrangement.idxOf_eq,ha,hb]
    by_cases e : j = z
    · subst j
      simp [List.idxOf_append_of_notMem hz]
    have hj : j ∈ m := (List.mem_cons.mp (eb ▸ (b.arr t).mem j)).resolve_left e
    rw [List.idxOf_append_of_mem hj, ite_eq_left (List.idxOf_lt_length_iff.mpr hj)]
    simp [e,Ne.symm e,add_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Rotate
