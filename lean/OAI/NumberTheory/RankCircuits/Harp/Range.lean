module

public import OAI.NumberTheory.RankCircuits.Harp.Charge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open EC

variable {E : Env}

/-- Note supported on one linear frequency in row r. -/
@[internal] def SingleRow (r : Row) (i : Note E) : Prop :=
  ∃ v : Cols, ifst i = oneRow E r v

namespace Score

/-- Notes possibly used **at b** are of specified kind. -/
def Range (s : Score E) (b : ℝˢ) (P : Note E → Prop) : Prop :=
  ∀ i ∈ HMeasure.supp (s.raw b), P i

/-- Throughout emissions, only specified notes. -/
def Uses (s : Score E) (P : Note E → Prop) : Prop :=
  ∀ b, s.Range b P

namespace Range
variable {b : ℝˢ} {P Q : Note E → Prop} {s t : Score E}

theorem mono (h : s.Range b P) (m : ∀ i, P i → Q i) : s.Range b Q :=
  fun i hi => m i (h i hi)

theorem zero : (0 : Score E).Range b P := by
  intro i hi; change _ ∈ HMeasure.supp 0 at hi; rw [HMeasure.supp_zero] at hi
  have : i ∉ (∅ : HFinset (Note E)) := by standardize; exact (Finset.notMem_empty _)
  contradiction

theorem add (h : s.Range b P) (g : t.Range b P) : (s+t).Range b P := by
  intro i hi; change _ ∈ HMeasure.supp (_+_) at hi; rw [HMeasure.supp_add] at hi
  have hu (U W : HFinset (Note E)) : i ∈ U ∪ W → i ∈ U ∨ i ∈ W := by
    standardize; intro h; exact (@Finset.mem_union _ (Classical.typeDecidableEq _) _ _ _).mp h
  exact (hu _ _ hi).elim (h i) (g i)

theorem atom {i} (hi : P i) : (atom i).Range b P := by
  intro j hj; change _ ∈ HMeasure.supp (HMeasure.dirac _) at hj
  rw [HMeasure.supp_dirac,HFinset.mem_singleton] at hj; exact hj.symm ▸ hi

theorem pedal (c) (lc mc) (h : s.Range b P) : (s.pedal c lc mc).Range b P :=
  fun i hi => h i (HMeasure.supp_scale (c b) (s.raw b) hi)

/-- Zero coefficient exception. -/
theorem pedal' (c) (lc mc) (h : c b ≠ 0 → s.Range b P) : (s.pedal c lc mc).Range b P := by
  by_cases z : c b = 0
  · intro i hi
    change _ ∈ HMeasure.supp (HMeasure.scale (c b) (s.raw b)) at hi
    rw [z,HMeasure.mem_supp] at hi
    generalize s.raw b = μ at hi
    exfalso
    standardize with hi
    change 0 < max 0 0 * μ.weight i at hi
    rw [max_self,zero_mul] at hi; exact (lt_irrefl _ hi)
  exact Range.pedal _ _ _ (h z)

theorem scale (c mc) (h : s.Range b P) : (s.scale c mc).Range b P :=
  Range.pedal _ _ _ h

theorem sum {I : Obj.{0}} [gS.Small I] (u : I → Score E) (l) (h : ∀ i, (u i).Range b P) :
    (sum u l).Range b P := by
  intro k hk
  let := gS.small_hFinite I
  obtain ⟨i,hi⟩ := (HMeasure.supp_sum (μ := fun i => (u i).raw b) (by legal)).mp hk
  exact h i _ hi

theorem chord (u q hq)
    (h : ∀ i : Rung E, EmitAt E q b (hval i) → ∀ z,
      P (probeNote (octave E (hval i) • u) z)) :
    (chord u q hq).Range b P := by
  unfold Harp.chord
  refine Range.pedal _ _ _ (Range.sum _ _ fun i => ?_)
  unfold partChord
  refine Range.pedal' _ _ _ fun ne => ?_
  have e : EmitAt E q b (hval i) := by
    by_contra n; exact ne (ite_eq_right n)
  exact Range.add (Range.atom (h i e _)) (Range.atom (h i e _))

theorem pen (r) (h : ∀ i l, P (tiltNote (peg E r i) l)) :
    (pen E r).Range b P :=
  Range.scale _ _ (Range.sum _ _ fun i => Range.sum _ _ fun l => Range.atom (h i l))

end Range

namespace Uses

variable {P Q : Note E → Prop} {s t : Score E}

theorem mono (h : s.Uses P) (m : ∀ i, P i → Q i) : s.Uses Q := fun b => (h b).mono m
theorem zero : (0 : Score E).Uses P := fun _ => Range.zero
theorem add (h : s.Uses P) (g : t.Uses P) : (s+t).Uses P := fun b => (h b).add (g b)
theorem scale (c mc) (h : s.Uses P) : (s.scale c mc).Uses P := fun b => (h b).scale _ _
theorem sum {I : Obj.{0}} [gS.Small I] (u : I → Score E) (l) (h : ∀ i, (u i).Uses P) :
    (sum u l).Uses P := fun b => Range.sum _ _ fun i => h i b

end Uses
end Score

theorem oneRow_nsmul (r v) (k : ℕˢ) :
    oneRow E r (k • v) = k • oneRow E r v := by
  standardize; funext x
  change Rack.oneRow _ _ x = k • Rack.oneRow _ _ x
  rw [Rack.oneRow_apply,Rack.oneRow_apply]
  simp only [Pi.smul_apply,smul_assoc,Finset.smul_sum]

open Score

variable (E : Env) (r : Row) (t : ℝˢ)

theorem uses_stem (s) : (stem E r t s).Uses (SingleRow r) := by
  intro b
  unfold stem
  refine Range.chord _ _ _ fun i _ z => ⟨octave E (hval i) • Stencil.vec s, ?_⟩
  rw [oneRow_nsmul]
  standardize; rfl

theorem uses_axial (x) : (axial E r t x).Uses (SingleRow r) :=
  uses_stem E r t _

theorem uses_pen : (pen E r).Uses (SingleRow r) := by
  intro b
  refine Range.pen r fun i l => ⟨Stencil.vec (Stencil.axis i), ?_⟩
  change _ = Stencil.rod E r (Stencil.axis i)
  rw [Stencil.axis_rod]
  standardize; rfl

theorem uses_bank : (bank E r t).Uses (SingleRow r) :=
  Uses.sum _ _ fun _ => uses_stem E r t _

theorem uses_j : (j E r t).Uses (SingleRow r) :=
  Uses.scale _ _ (Uses.add (Uses.scale _ _ (uses_bank E r t))
    (Uses.sum _ _ fun _ => uses_stem E r t _))

theorem uses_ign : (ign E r t).Uses (SingleRow r) :=
  Uses.add (uses_j E r t) (uses_pen E r)

theorem uses_proxy : (proxy E r t).Uses (SingleRow r) :=
  Uses.add (Uses.scale _ _ (uses_bank E r t)) (uses_pen E r)

theorem uses_flash (k) : (flash E r t k).Uses (SingleRow r) :=
  Uses.add (Uses.add (uses_axial E r t _) (Uses.scale _ _ (uses_j E r t))) (uses_pen E r)

end OAI.NumberTheory.RankCircuits.Harp
