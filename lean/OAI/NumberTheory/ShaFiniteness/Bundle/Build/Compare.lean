module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Build.Test
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Twist

/-!
# Comparing windows after modification
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower


namespace Tower
variable {H : Stage} {M : H.Motion} {T S : Tower M}

theorem Sub.rollWin_mem_cut (U : T.Sub) (L K : T.Lat) (s) (z) :
    L.rollWin K s z ∈ U.cut (L.down s) (K.down s) ↔ z ∈ U.cut L K := by
  rw [Tower.Sub.mem_cut, Tower.Sub.mem_cut]
  constructor
  · rintro ⟨⟨x,hx⟩,hu,e⟩
    obtain ⟨x,rfl⟩ := (T.roll s).surjective x
    refine ⟨⟨x, Lat.roll_mem_down.mp hx⟩, (U.roll_mem s x).mp hu,
      (L.rollWin K s).injective ?_⟩
    simpa using! e
  · rintro ⟨x,hx,rfl⟩
    rw [Lat.rollWin_cls]
    exact ⟨_,(U.roll_mem _ _).mpr hx,rfl⟩

theorem Lat.len_eq_rollWin {L K : T.Lat} {s} {U : (L.window K).Cut}
    {V : ((L.down s).window (K.down s)).Cut}
    (h : ∀ z, L.rollWin K s z ∈ V ↔ z ∈ U) : len V = len U := by
  let g : M.twist s (L.window K) ⟶ₒ (L.down s).window (K.down s) :=
    ⟨_,Motion.as_src.mp (L.semi_rollWin K s)⟩
  have e : g.map (M.twistCut s U) = V := by
    apply le_antisymm
    · exact Obj.Hom.map_le.mpr fun z hz => (h z).mpr hz
    intro y hy
    obtain ⟨z,rfl⟩ := (L.rollWin K s).surjective y
    exact Obj.Hom.mem_map.mpr ⟨z,(h z).mp hy,rfl⟩
  rw [← e, Obj.Hom.len_map_of_injective, Motion.len_twistCut]
  exact (L.rollWin K s).injective

namespace Challenge
variable {f : T ⟶ₜ S} (C : Challenge f) (a b : Endpt f)

theorem Endpt.map_roll (s z) :
    (a.down s).map (b.down s) (a.src.rollWin b.src s z) =
      a.dst.rollWin b.dst s (a.map b z) := by
  obtain ⟨x,rfl⟩ := a.src.cls_surj b.src z
  simp only [Endpt.map, Endpt.down, Lat.rollWin_cls, Hom.win_cls]
  erw [Hom.win_cls]
  apply congrArg
  exact Subtype.ext (f.map_roll ..)

theorem excess_down (s) : C.excess (a.down s) (b.down s) = C.excess a b := by
  unfold excess
  refine congrArg₂ (· - ·) (Lat.len_eq_rollWin (s:=s) fun z => ?_)
    (Lat.len_eq_rollWin (C.U.rollWin_mem_cut _ _ s))
  erw [stopCut, stopCut, Cut.mem_inf, Cut.mem_inf,
    Obj.Hom.mem_comap, Obj.Hom.mem_comap, Endpt.map_roll]
  exact and_congr (C.X.rollWin_mem_cut ..) (C.Y.rollWin_mem_cut ..)

theorem Endpt.ev_down_le : ∀ᶠ s in atTop, a.down s ≤ b :=
  (a.src.ev_down_le b.src).and (a.dst.ev_down_le b.dst)

theorem Endpt.down_down (s t) : (a.down s).down t = a.down (s+t) := by
  simp [Endpt.down, Lat.down_down]

/-- Change left endpoint from b to a. Loss on a, plus the change of
charge, is bounded by loss on b with a sufficiently wide window. -/
theorem compare (m : M.unit = 1) (d) :
    ∃ d', C.loss a (a.down d) + C.charge a b ≤ C.loss b (b.down d') := by
  obtain ⟨s,hs⟩ : ∃ s, a ≤ b.down s :=
    ((a.src.ev_le_down b.src).and (a.dst.ev_le_down b.dst)).exists
  obtain ⟨t,hst,hta,htd⟩ := ((eventually_ge_atTop s).and ((b.ev_down_le a).and
    (b.ev_down_le (a.down d)))).exists
  refine ⟨t-s, ?_⟩
  have k : b.down (t-s) ≤ b :=
    ⟨b.src.down_le (sub_nonneg.mpr hst), b.dst.down_le (sub_nonneg.mpr hst)⟩
  calc
    _ ≤ C.loss a (b.down t) + C.charge a b :=
      add_le_add (C.loss_le _ htd) le_rfl
    _ = C.excess a (b.down t) := by
      rw [C.excess_eq m hta, ← C.charge_add a b (b.down t), C.charge_down, add_zero]
    _ ≤ C.excess (b.down s) (b.down t) := C.excess_le hta hs
    _ = C.excess b (b.down (t-s)) := by
      simpa [Endpt.down_down] using C.excess_down b (b.down (t-s)) s
    _ = _ := by rw [C.excess_eq m k, C.charge_down, add_zero]

end Challenge
end Tower

end OAI.NumberTheory.ShaFiniteness
