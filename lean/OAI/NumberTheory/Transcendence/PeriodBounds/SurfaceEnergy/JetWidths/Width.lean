module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.EnergyJets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.JetBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.SpanLimits


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice CAT Circuit Filter JetCost
open scoped Topology Kronecker

variable {ι : Type} {w : ThermalScale ι} {n p : ι → ℕ+} {M δ : ℝ}

/-! ## Canonical widths -/

lemma depth_val (b : ι) (h : w.temp b ≤ M) :
    (depth w M b).val = ⌊M / w.temp b⌋₊ :=
  max_eq_right (Nat.le_floor (by simpa using (le_div_iff₀ (w.temp_pos b)).mpr (by simpa)))

lemma eventually_depth_val (w : ThermalScale ι) (h : 0 < M) :
    ∀ᶠ b in w.U, (depth w M b).val = ⌊M / w.temp b⌋₊ := by
  filter_upwards [(Leakage.tendsto_temp_zero w).eventually (ge_mem_nhds h)] with b hb using
    depth_val b hb

lemma slice_val (w : ThermalScale ι) (h : 0 < δ) (b : ι) :
    (slice w δ b).val = ⌈δ / w.temp b⌉₊ :=
  max_eq_right (Nat.ceil_pos.mpr (div_pos h (w.temp_pos b)))

lemma hotter (w : ThermalScale ι) : Tendsto w.temp w.U (𝓝[>] 0) :=
  temperature_lim w

lemma span_depth (w : ThermalScale ι) (h : 0 < M) : Span w (depth w M) M := by
  refine ⟨h, ((tendsto_nat_floor_mul_div_atTop h.le).comp (inv_temp_lim w)).congr' ?_⟩
  filter_upwards [eventually_depth_val w h] with b hb
  simp only [Function.comp_apply, hb, div_eq_mul_inv, inv_inv]
  exact mul_comm _ _

lemma span_slice (w : ThermalScale ι) (h : 0 < δ) : Span w (slice w δ) δ := by
  refine ⟨h, ((tendsto_nat_ceil_mul_div_atTop h.le).comp (inv_temp_lim w)).congr fun b => ?_⟩
  simp only [Function.comp_apply, slice_val w h, div_eq_mul_inv, inv_inv]
  exact mul_comm _ _

/-- Canonical mesh at bounded temperatures. -/
lemma mesh_of_large (T : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ m > 0, T ≤ m ∧ ∀ {M : ℝ}, m ≤ M → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ {ι : Type} (w : ThermalScale ι), (∀ b, w.temp b ≤ T) →
        Mesh w (depth w M) (slice w δ) M δ c := by
  obtain ⟨R,hR⟩ := exists_gt (max T 0)
  obtain ⟨hrT,hr⟩ := max_lt_iff.mp hR
  have q : 0 < (1 + R) / c := by positivity
  refine ⟨2 * R + (1 + R) / c, by positivity, by linarith, fun {M} hm {δ} hδ e _ w hw =>
    ⟨span_depth w (by linarith), span_slice w hδ, fun b => ?_, fun b => ?_⟩⟩
  · rw [depth_val b (by linarith [hw b])]
    exact Nat.le_floor ((le_div_iff₀ (w.temp_pos b)).mpr (by push_cast; linarith [hw b]))
  rw [depth_val b (by linarith [hw b]), slice_val w hδ]
  apply le_of_mul_le_mul_right _ (w.temp_pos b)
  have bp := w.temp_pos b
  have hfloor := (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one (M / w.temp b))
  apply le_trans (b := 1 + R)
  · have hceil := Nat.ceil_lt_add_one (div_pos hδ bp).le
    have hh := (lt_div_iff₀ bp).mp (sub_lt_iff_lt_add.mpr hceil)
    linarith [hw b]
  rw [mul_assoc]
  apply (div_le_iff₀' hc).mp
  linarith [hw b]

universe u

lemma View.canonical {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {s : MeromorphicJets.Seed S J} {P : J → Port S} {t : MeromorphicJets.Scope S} {R : ℝ}
    (h : View.{u} s P t R) (T : ℝ) :
    ∃ C > 0, ∃ M₀ > 0, T ≤ M₀ ∧
      ∀ M ≥ M₀, ∀ ε > 0, ∃ d > 0, ∀ δ, 0 < δ → δ ≤ d →
        ∀ [Sound] [HasCellAction] {ι : Type} {W : Env ι} (_ : ∀ b, W.t b ≤ T)
          (X : ThermalReg W.thermalScale) (z : ι → S), (∀ b, z b ∈ MeromorphicJets.wet P) →
            Focus.{u} s P t X (depth W.thermalScale M) (slice W.thermalScale δ) R C δ ε z := by
  obtain ⟨C,hC,c,hc,M₀,_,g⟩ := h
  obtain ⟨m,hm,hT,k⟩ := mesh_of_large T hc
  refine ⟨C,hC,max m M₀,hm.trans_le (le_max_left ..), hT.trans (le_max_left ..), ?_⟩
  intro M hM ε hε
  obtain ⟨d,hd,z⟩ := g M (max_le_iff.mp hM).2 ε hε
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro δ hδ e _ _ _ W hw X
  exact z δ hδ (le_min_iff.mp e).1 X
    (k (max_le_iff.mp hM).1 hδ (le_min_iff.mp e).2 W.thermalScale hw)

/-! ## Width -/

lemma Span.sized (h : Span w n M) : Sized w n :=
  .of_tendsto h.pos h.tendsto

lemma Span.width (h : Span w n M) : widthOf w n = M :=
  widthOf_eq h.tendsto

lemma span_sized (h : Sized w n) : Span w n (widthOf w n) :=
  ⟨h.pos, h.tendsto⟩

lemma Span.prod (h : Span w n M) (m : ℕ+) :
    Span w (fun b => n b * m) (M * m.val) :=
  ⟨mul_pos h.pos (by positivity), (h.tendsto.mul_const _).congr fun b => by
    rw [mul_assoc, PNat.mul_coe, Nat.cast_mul]⟩

lemma Span.eventually (h : Span w n M) (k : Span w p δ)
    {c : ℝ} (hc : δ < c * M) :
    ∀ᶠ b in w.U, ((p b).val : ℝ) ≤ c * (n b).val := by
  filter_upwards [k.tendsto.eventually_lt (h.tendsto.const_mul c) hc] with b hb
  rw [mul_left_comm c] at hb
  exact le_of_mul_le_mul_left hb.le (w.temp_pos b)

/-- Dimension has positive span. -/
structure Wide (A : ThermalReg w) (M : ℝ) : Prop where
  pos : 0 < M
  tendsto : Tendsto (fun b => w.temp b * A.dim b) w.U (𝓝 M)

private lemma Wide.broad {A : ThermalReg w} (h : Wide A M) : SpanAt (modeBulk w) A M :=
  ⟨h.pos, h.tendsto.congr fun _ => by simp [modeBulk, mul_comm]⟩

private lemma Span.broad (h : Span w n M) : SpanAt (modeBulk w) (pmodes w n) M :=
  h.width ▸ h.sized.span

lemma Span.modes (h : Span w n M) : Wide (pmodes w n) M :=
  ⟨h.broad.pos, h.broad.heat⟩

lemma Span.shelf (h : Span w n M) (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] :
    Wide (shelf w J n) (Fintype.card J * M) :=
  let s := h.broad.const J
  ⟨s.pos, s.heat⟩

namespace Wide

variable {A B : ThermalReg w}

lemma toll (h : Wide A M) : Toll w A.dim 0 :=
  h.broad.toll

lemma combine (h : Wide A M) (k : Wide B δ) : Wide (A.combine B) (M + δ) :=
  ⟨add_pos h.pos k.pos, (h.tendsto.add k.tendsto).congr fun b => by
    rw [← mul_add]
    exact congrArg _ (Frame.dim_sum A.toFrame B b).symm⟩

lemma peer (h : Wide A M) (k : Wide B δ) : ComparableDims w A B :=
  h.broad.peer k.broad

lemma ratio (h : Wide A M) (k : Wide B δ) :
    w.pace.ratio A.bulk B.bulk = M / δ :=
  h.broad.ratio_to k.broad

lemma ratio_lim (h : Wide A M) (k : Wide B δ) :
    Tendsto (fun b => A.dim b / B.dim b) w.U (𝓝 (M / δ)) :=
  h.ratio k ▸ (h.peer k).fits.limit

-- Compare JetCost.ratio_amp with spectator first
lemma ratio_left (h : Wide A M) (k : Wide B δ) (X : ThermalReg w) :
    w.pace.ratio (X ◇ A).bulk (X ◇ B).bulk = M / δ :=
  (h.broad.boost X).ratio_to (k.broad.boost X)

lemma peer_left (h : Wide A M) (k : Wide B δ) (X : ThermalReg w) :
    ComparableDims w (X ◇ A).toReg (X ◇ B).toReg :=
  (ComparableDims.refl X.toReg).prod (h.peer k)

lemma cheap (h : Wide A M) (k : Wide B δ)
    {P : PMat B A} {f : ι → ℝ} {r : ℝ} (hf : Toll w f r)
    (he : ∀ᶠ b in w.U, ∀ i j, ‖P b i j‖ ≤ f b) :
    Fare w P r :=
  h.broad.cheap k.broad hf he

end Wide

lemma toll_exp {f : ι → ℝ} {r : ℝ}
    (h : Tendsto (fun b => w.temp b * f b) w.U (𝓝 r)) :
    Toll w (fun b => Real.exp (f b)) r := by
  intro s hs
  filter_upwards [h.eventually (ge_mem_nhds hs)] with b hb
  exact Real.exp_le_exp.mpr ((le_div_iff₀' (w.temp_pos b)).mpr hb)

lemma Span.toll_exp (h : Span w n M) (c : ℝ) :
    Toll w (fun b => Real.exp (c * (n b).val)) (c * M) :=
  JetWidths.toll_exp (h.width ▸ h.sized.const_mul c)

lemma Wide.cheap_exp {A B : ThermalReg w} (h : Wide A M) (k : Wide B δ) {L : ℝ}
    (hn : Span w n L) {c : ℝ} {P : PMat B A}
    (he : ∀ᶠ b in w.U, MeromorphicJets.eBound (P b) (c * (n b).val)) :
    Fare w P (c * L) :=
  h.cheap k (hn.toll_exp c) he

/-! ## Matrix shorthand -/

open Matrix

section
variable {α β γ : ι → Type} (X : ThermalReg w)

lemma overX_add (P Q : ∀ b, Matrix (β b) (α b) ℂ) :
    overX X (P + Q) = overX X P + overX X Q :=
  funext fun _ => kronecker_add ..

lemma overX_zero :
    overX X (0 : ∀ b, Matrix (β b) (α b) ℂ) = 0 :=
  funext fun _ => kronecker_zero ..

lemma overX_neg (P : ∀ b, Matrix (β b) (α b) ℂ) :
    overX X (-P) = -overX X P :=
  (eq_neg_iff_add_eq_zero.mpr
    (by rw [← overX_add, neg_add_cancel, overX_zero]))

lemma overX_sub (P Q : ∀ b, Matrix (β b) (α b) ℂ) :
    overX X (P - Q) = overX X P - overX X Q := by
  rw [sub_eq_add_neg, overX_add, overX_neg, sub_eq_add_neg]

lemma overX_one [∀ b, DecidableEq (α b)] :
    overX X (1 : ∀ b, Matrix (α b) (α b) ℂ) = 1 :=
  funext fun _ => one_kronecker_one

lemma overX_mul_apply [∀ b, Fintype (β b)]
    (Q : ∀ b, Matrix (γ b) (β b) ℂ) (P : ∀ b, Matrix (β b) (α b) ℂ) (b : ι) :
    overX X Q b * overX X P b = overX X (fun b => Q b * P b) b := by
  rw [overX, overX, ← mul_kronecker_mul, Matrix.one_mul]
  rfl

lemma overX_mul [∀ b, Fintype (β b)]
    (Q : ∀ b, Matrix (γ b) (β b) ℂ) (P : ∀ b, Matrix (β b) (α b) ℂ) :
    overX X (fun b => Q b * P b) = (fun b => overX X Q b * overX X P b) :=
  funext fun _ => (overX_mul_apply ..).symm

lemma overX_star (P : ∀ b, Matrix (β b) (α b) ℂ) :
    overX X (fun b => (P b)ᴴ) = (fun b => (overX X P b)ᴴ) := by
  funext b
  rw [overX, overX, conjTranspose_kronecker, conjTranspose_one]

lemma fare_overX [∀ b, Fintype (α b)] [∀ b, Fintype (β b)] [∀ b, DecidableEq (α b)]
    {P : ∀ b, Matrix (β b) (α b) ℂ} {r : ℝ} (h : Fare w P r) :
    Fare w (overX X P) r :=
  (Fare.one.kron h).mono (zero_add _).le

end

lemma Wide.easy_over {A B : ThermalReg w} (h : Wide A M) (k : Wide B δ)
    (X : ThermalReg w) {r : ℝ} {P : PMat B A} (hp : Fare w P r) :
    Easy (X ◇ A) (X ◇ B) (overX X P) :=
  ⟨h.peer_left k X, r, fare_overX X hp⟩

/-! ## Decay estimates -/

open scoped Matrix.Norms.L2Operator
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {J : Type} {s : MeromorphicJets.Seed S J} {P : J → Port S} {r : ℝ}

lemma decay_of_add (hr : 0 < r) {C : ℝ} (hc : 0 < C)
    (h : ∀ i j m l, ‖s.G P i j m l‖ ≤ C * Real.exp (-r * ((m : ℝ) + l + 1))) :
    Decay s P r := by
  refine ⟨hr,C,hc,fun i j m l => (h i j m l).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
  exact mul_le_mul_of_nonpos_left (max_le (by linarith) (by linarith)) (by linarith)

lemma exists_decay_of_add
    (h : ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ i j m l,
      ‖s.G P i j m l‖ ≤ C * Real.exp (-r * ((m : ℝ) + l + 1))) :
    ∃ r, Decay s P r :=
  -- as Wage.current_decay
  let ⟨r,hr,_,hc,k⟩ := h
  ⟨r, decay_of_add hr hc k⟩

variable [Fintype J] [DecidableEq J]

lemma Decay.norm (h : Decay s P r) : ∃ K > 0, ∀ m n, ‖s.mat P m n‖ ≤ K := by
  let f (i : ℕ) := Real.exp (i * (-r / 2))
  let F (n : ℕ) := ∑ i : J × Fin n, f i.2
  have hf : Summable f := Real.summable_exp_nat_mul_iff.mpr (by linarith [h.pos])
  let K := Fintype.card J * ∑' i, f i
  have hK (n) : F n ≤ K := by
    simp only [F, K, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fin.sum_univ_eq_sum_range]
    gcongr
    exact hf.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
  have hF (n) : 0 ≤ F n := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have : 0 ≤ K := (hF 0).trans (hK _)
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨C * (K * K) + 1, by positivity, fun m n => ?_⟩
  refine (l2_opNorm_le_sum_norm _).trans ?_
  apply le_trans (b := C * (F m * F n))
  · simp only [F]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hb ..).trans ?_
    unfold f
    rw [← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    generalize (i.2.val : ℝ) = a
    generalize (j.2.val : ℝ) = b
    nlinarith [le_max_left a b, le_max_right a b, h.pos]
  · refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hK _) (hK _) (hF _) this) hC.le

lemma Decay.fare_curve (h : Decay s P r) (w : ThermalScale ι) (n m : ι → ℕ+) :
    Fare w (curve s P n m) 0 :=
  let ⟨_,_,k⟩ := h.norm
  .of_bdd (.of_forall fun _ => k ..)

variable [Nonempty J]

lemma Decay.fare (h : Decay s P r) (X : ThermalReg w) (n : ι → ℕ+) :
    Fare w (graphMat s P X n) 0 :=
  fare_overX X (h.fare_curve w n n)

lemma Decay.easy (h : Decay s P r) (X : ThermalReg w) (n : ι → ℕ+) :
    Easy (letter X J n) (letter X J n) (graphMat s P X n) :=
  ⟨.refl _, 0, h.fare X n⟩

lemma Decay.tail (h : Decay s P r) (hn : Span w n M) (hp : Span w p δ) :
    Fare w (curveTail s P n p) (-r * δ) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  have ht := ((Toll.const C).mul (hp.toll_exp (-r)) fun _ => Real.exp_nonneg _).mono
    (zero_add _).le
  refine (hn.shelf J).cheap (hn.shelf J) ht (.of_forall fun b i j => ?_)
  rw [curveTail, Matrix.of_apply]
  split
  · rw [norm_zero]
    positivity
  rename_i e
  have he : (p b).val ≤ max i.2.val j.2.val := not_lt.mp (by simpa using e)
  refine (hb i.1 j.1 i.2 j.2).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast he) (neg_nonpos.mpr h.pos.le)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths
