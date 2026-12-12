module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.MeromorphicTransport
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Jets
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology Matrix

variable {ι : Type}
variable {w : ThermalScale ι} {l m : ι → ℕ+} {a b : ℝ}

lemma temp_lim (w : ThermalScale ι) : Tendsto w.temp w.U (𝓝 0) :=
  Leakage.tendsto_temp_zero w

lemma temperature_lim (w : ThermalScale ι) : Tendsto w.temp w.U (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨temp_lim w, .of_forall w.temp_pos⟩

lemma inv_temp_lim (w : ThermalScale ι) : Tendsto (fun i => (w.temp i)⁻¹) w.U atTop :=
  tendsto_inv_nhdsGT_zero.comp (temperature_lim w)

lemma widthOf_eq (h : Tendsto (fun i => w.temp i * ↑(l i).val) w.U (𝓝 a)) :
    widthOf w l = a :=
  h.limUnder_eq

lemma Sized.tendsto (h : Sized w l) :
    Tendsto (fun i => w.temp i * ↑(l i).val) w.U (𝓝 (widthOf w l)) := by
  obtain ⟨a,b,_,h⟩ := h
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := a) (b := b)).ultrafilter_le_nhds
    (w.U.map _) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

lemma Sized.pos (h : Sized w l) : 0 < widthOf w l :=
  let ⟨_,_,ha,e⟩ := h
  ha.trans_le (ge_of_tendsto h.tendsto (e.mono fun _ hi => hi.1))

lemma Sized.of_tendsto (ha : 0 < a)
    (h : Tendsto (fun i => w.temp i * ↑(l i).val) w.U (𝓝 a)) :
    Sized w l :=
  ⟨_,_,half_pos ha,h.eventually (Icc_mem_nhds (half_lt_self ha) (lt_add_one a))⟩

lemma dim_pmodes (w : ThermalScale ι) (l : ι → ℕ+) (i) :
    (pmodes w l).dim i = ↑(l i).val :=
  congrArg _ (Fintype.card_fin _)

/-- A useful dimension annotation. -/
structure SpanAt (d : Bulk ι) (X : ThermalReg w) (a : ℝ) : Prop where
  pos : 0 < a
  lim : Tendsto (fun i => X.dim i / d i) w.U (𝓝 a)

/-- Unit bulk for mode indices. -/
def modeBulk (w : ThermalScale ι) : Bulk ι :=
  ⟨fun i => (w.temp i)⁻¹, fun i => inv_pos.mpr (w.temp_pos i)⟩

abbrev feeBulk (X : ThermalReg w) : Bulk ι := X.bulk * modeBulk w

variable {X Y : ThermalReg w} {d : Bulk ι}

lemma Sized.span (h : Sized w l) :
    SpanAt (modeBulk w) (pmodes w l) (widthOf w l) :=
  ⟨h.pos, h.tendsto.congr fun i => by rw [dim_pmodes]; simp [modeBulk, mul_comm]⟩

namespace SpanAt

lemma fits (h : SpanAt d X a) : w.pace.Fits X.bulk d := ⟨_, h.lim⟩

lemma ratio (h : SpanAt d X a) : w.pace.ratio X.bulk d = a :=
  h.lim.limUnder_eq

lemma back (h : SpanAt d X a) : w.pace.Fits d X.bulk :=
  ⟨a⁻¹, by simpa using h.lim.inv₀ h.pos.ne'⟩

lemma peer (h : SpanAt d X a) (k : SpanAt d Y b) :
    ComparableDims w X Y :=
  ⟨h.fits.trans k.back, k.fits.trans h.back⟩

lemma ratio_to (h : SpanAt d X a) (k : SpanAt d Y b) :
    w.pace.ratio X.bulk Y.bulk = a / b :=
  (eq_div_iff k.pos.ne').mpr (by rw [← k.ratio,
    (h.peer k).fits.ratio_mul k.fits, h.ratio])

lemma boost (h : SpanAt d X a) (Y : ThermalReg w) :
    SpanAt (Y.bulk * d) (Y ◇ X) a :=
  ⟨h.pos, h.lim.congr fun i => by
    rw [Bulk.mul_apply]
    change _ = (Y.toFrame.prod X.toFrame).dim i / (Y.dim i * _)
    rw [Frame.dim_prod, mul_div_mul_left _ _ (Y.dim_pos i).ne']⟩

lemma const (h : SpanAt d X a) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    SpanAt d (ThermalReg.const w J ◇ X) (Fintype.card J * a) :=
  ⟨mul_pos (Nat.cast_pos.mpr Fintype.card_pos) h.pos,
   (h.lim.const_mul _).congr fun i => by
    rw [← mul_div_assoc]
    congr 1
    exact (Frame.dim_prod (ThermalReg.const w J).toFrame X.toFrame i).symm⟩

lemma heat (h : SpanAt (modeBulk w) X a) :
    Tendsto (fun i => w.temp i * X.dim i) w.U (𝓝 a) :=
  h.lim.congr fun i => by simp [modeBulk, mul_comm]

lemma toll (h : SpanAt (modeBulk w) X a) :
    Toll w X.dim 0 :=
  .of_temp_mul (h.heat.eventually (ge_mem_nhds (lt_add_one a)))

lemma cheap (h : SpanAt (modeBulk w) X a) (k : SpanAt (modeBulk w) Y b)
    {P : PMat Y X} {f : ι → ℝ} {r : ℝ} (hf : Toll w f r)
    (he : ∀ᶠ i in w.U, ∀ y x, ‖P i y x‖ ≤ f i) :
    Fare w P r := by
  refine .of_gt fun s hs => Fare.of_entries _ _ h.toll k.toll ?_
  filter_upwards [hf s hs, he] with i hi hi' using fun y x => (hi' y x).trans hi

end SpanAt

lemma Sized.mul (h : Sized w l) {r : ι → ℝ} (hr : Tendsto r w.U (𝓝 a)) :
    Tendsto (fun i => w.temp i * (r i * ↑(l i).val)) w.U (𝓝 (a * widthOf w l)) :=
  (hr.mul h.tendsto).congr fun _ => mul_left_comm ..

lemma Sized.const_mul (h : Sized w l) (c : ℝ) :
    Tendsto (fun i => w.temp i * (c * ↑(l i).val)) w.U (𝓝 (c * widthOf w l)) :=
  h.mul tendsto_const_nhds

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
