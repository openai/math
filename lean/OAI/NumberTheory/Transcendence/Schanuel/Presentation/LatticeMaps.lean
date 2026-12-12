module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.NormBound
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ThermalScale

/-!
# Elementary arrows at floor level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Sound] {W : Env ι}

section

variable {X : Frame ι} {Y : Reg ι} {x : Lat W Y.bulk X}
    {y : Floor W Y} {M : Mats Y.toFrame X} {r : ℝ}

lemma Lat.Arrow.of_shift_gt (h : ∀ s, r < s → x.Arrow (ShiftedLattice.shift y s) M) :
    x.Arrow (ShiftedLattice.shift y r) M :=
  of_shift fun s hs => by
    simpa only [shift_shift] using h (r + s) (lt_add_of_pos_right r hs)

lemma Lat.Arrow.scaled (h : x.Arrow y M) {N : Mats Y.toFrame X}
    (hn : ∀ s, r < s → ∀ᶠ i in W.U, ∃ c : ℂ, ‖c‖ ≤ Real.exp (s / W.t i) ∧ N i = c • M i) :
    x.Arrow (ShiftedLattice.shift y r) N :=
  of_shift_gt fun _ hs => h.smul (hn _ hs)

lemma Lat.Arrow.of_toll (h : x.Arrow y M) {c : ι → ℂ} (hn : Toll W (fun i => ‖c i‖) r) :
    x.Arrow (ShiftedLattice.shift y r) (fun i => c i • M i) :=
  h.scaled fun _ hs => (hn _ hs).mono fun _ hi => ⟨_, hi, rfl⟩

end

section

variable (X Y : Reg ι) {M : Mats Y.toFrame X} {z : ι → ℝ}

omit [Sound] in
lemma Rep.wire_contraction (hz : W.Mild (fun i => |z i| / W.eps i))
    (p : W.Fits X.bulk Y.bulk) (h : ∀ᶠ i in W.U, ‖M i‖ ≤ 1) :
    ((wire W X z hz).rescale p).Lit (wire W Y z hz) M := by
  refine ⟨fun _ => 0, by simpa using W.mild_const 0, ?_⟩
  filter_upwards [h] with i hi
  exact ⟨M i, Cost.atom _ _ hi, PP.wire_action ..⟩

lemma Floor.wire_arrow (hz : W.Mild (fun i => |z i| / W.eps i)) {r : ℝ}
    (p : W.Fits X.bulk Y.bulk) (h : Fare W M r) :
    ((Rep.wire W X z hz).lat.rescale p).Arrow (shift (Rep.wire W Y z hz).lat r) M := by
  rw [← Rep.rescale_lat]
  apply Lat.Arrow.of_shift_gt
  intro s hs
  let c : ι → ℂ := fun i => Real.exp (s / W.t i)
  let N : Mats Y.toFrame X := fun i => (c i)⁻¹ • M i
  have norm_c (i) : ‖c i‖ = Real.exp (s / W.t i) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn : ∀ᶠ i in W.U, ‖N i‖ ≤ 1 := by
    filter_upwards [h s hs] with i hi
    rw [norm_smul, norm_inv, norm_c, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact hi
  apply (Rep.wire_contraction X Y hz p hn).lat_arrow.smul
  refine .of_forall fun i => ⟨c i, (norm_c i).le, (smul_inv_smul₀ ?_ _).symm⟩
  simp [c]

lemma Floor.arrow_origin {r : ℝ} (p : W.Fits X.bulk Y.bulk) (h : Fare W M r) :
    ((origin W X).rescale p).Arrow (shift (origin W Y) r) M :=
  wire_arrow X Y _ p h

end
