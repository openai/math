module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Growth
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

/-!
# Comparable scales

Cell-level volume and call quantities are normalized by register dimension.
`ComparableDims` will ensure that the two dimension normalizations along an arrow are
compatible; knowing this in both directions allows us to reflect as well
as preserve equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Topology

variable {ι : Type}

/-- Growth parameter underlying the thermal data. -/
abbrev ThermalScale.pace (w : ThermalScale ι) : Pace ι := ⟨w.U, w.eps, w.eps_pos, w.eps_lim⟩

/-- Mutual comparability of register sizes in the ultrafilter. -/
structure ComparableDims (w : ThermalScale ι) (X Y : Reg ι) : Prop where
  fits : w.pace.Fits X.bulk Y.bulk
  back : w.pace.Fits Y.bulk X.bulk

namespace ComparableDims

variable {w : ThermalScale ι} {X Y Z T : Reg ι}

lemma refl (X : Reg ι) : ComparableDims w X X := ⟨Pace.fits_refl .., Pace.fits_refl ..⟩

lemma symm (h : ComparableDims w X Y) : ComparableDims w Y X := ⟨h.back, h.fits⟩

lemma trans (h : ComparableDims w X Y) (k : ComparableDims w Y Z) : ComparableDims w X Z :=
  ⟨h.fits.trans k.fits, k.back.trans h.back⟩

lemma of_tendsto {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun i => X.dim i / Y.dim i) w.U (𝓝 r)) : ComparableDims w X Y := by
  refine ⟨⟨_, h⟩, r⁻¹, ?_⟩
  simpa using h.inv₀ hr.ne'

lemma of_mul {r : ℝ} (hr : 0 < r)
    (h : ∀ i, X.dim i = r * Y.dim i) : ComparableDims w X Y :=
  of_tendsto hr <| tendsto_const_nhds.congr fun i => ((div_eq_iff (Y.dim_pos i).ne').mpr (h i)).symm

lemma of_dim (h : ∀ i, X.dim i = Y.dim i) : ComparableDims w X Y :=
  of_mul one_pos fun i => by rw [h, one_mul]

lemma of_equiv (e : ∀ i, X i ≃ Y i) : ComparableDims w X Y :=
  of_dim fun i => congrArg _ (Fintype.card_congr (e i))

lemma limit (h : ComparableDims w X Y) :
    Tendsto (fun i => X.dim i / Y.dim i) w.U (𝓝 (w.pace.ratio X.bulk Y.bulk)) :=
  h.fits.limit

lemma ratio_pos (h : ComparableDims w X Y) : 0 < w.pace.ratio X.bulk Y.bulk :=
  h.fits.ratio_pos h.back

lemma prod (h : ComparableDims w X Y) (k : ComparableDims w Z T) : ComparableDims w (X.prod Z) (Y.prod T) := by
  constructor <;> rw [Reg.bulk_prod, Reg.bulk_prod]
  · exact h.fits.mul k.fits
  · exact h.back.mul k.back

lemma const_left (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (X : Reg ι) :
    ComparableDims w ((Reg.const _ A).prod X) X :=
  of_mul (Nat.cast_pos.mpr (Fintype.card_pos (α := A))) fun _ => Frame.dim_prod ..

lemma const_right (X : Reg ι) (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] :
    ComparableDims w (X.prod (.const _ A)) X :=
  (of_equiv (fun _ => Equiv.prodComm _ A)).trans (const_left A X)

lemma sums (h : ComparableDims w X Z) (k : ComparableDims w Y Z) : ComparableDims w (X.sum Y) Z :=
  of_tendsto (add_pos h.ratio_pos k.ratio_pos) <| (h.limit.add k.limit).congr fun _ => by
    simp only [Frame.dim_sum, add_div]

lemma left (h : ComparableDims w X Y) : ComparableDims w X (X.sum Y) :=
  ((refl _).sums h.symm).symm

lemma right (h : ComparableDims w X Y) : ComparableDims w Y (X.sum Y) :=
  (h.sums (refl _)).symm

private lemma fits_sum (h : ComparableDims w X Y) (k : ComparableDims w Z T) :
    w.pace.Fits (X.sum Z).bulk (Y.sum T).bulk := by
  let r := max (w.pace.ratio X.bulk Y.bulk) (w.pace.ratio Z.bulk T.bulk) + 1
  have hr := lt_add_one (max (w.pace.ratio X.bulk Y.bulk) (w.pace.ratio Z.bulk T.bulk))
  apply Pace.fits_of_bound (C := r)
  filter_upwards [h.limit.eventually (ge_mem_nhds ((le_max_left ..).trans_lt hr)),
    k.limit.eventually (ge_mem_nhds ((le_max_right ..).trans_lt hr))] with i hi hi'
  rw [div_le_iff₀ ((Y.sum T).bulk.pos i)]
  simp only [Reg.bulk_apply, Reg.sum, Frame.dim_sum, mul_add]
  exact add_le_add ((div_le_iff₀ (Y.dim_pos i)).mp hi) ((div_le_iff₀ (T.dim_pos i)).mp hi')

lemma sum (h : ComparableDims w X Y) (k : ComparableDims w Z T) : ComparableDims w (X.sum Z) (Y.sum T) :=
  ⟨fits_sum h k, fits_sum h.symm k.symm⟩

end ComparableDims
