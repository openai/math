module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GridTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Near
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Dilation
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitHeight
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.EndpointStability
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify

/-!
# The absolute gauge

If the step at the origin and the item being read have their difference
conserved through a wide band, we can predict the **absolute** size on
that band just from the absolute gauge length on the pad. Applying this
on intervals also gives tail readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

section

variable [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}

section
variable {I : Type} [Finite I]

lemma length_chop [Nesting] (a : FullBand B t I) (H : Ω → Region) (c : Ω → ℤ) :
    (a.onBand H).length =
      (a.onBand (fun ω => (H ω).low (c ω))).length +
      (a.onBand (fun ω => (H ω).high (c ω))).length := by
  unfold FullBand.onBand
  rw [← Obj.length_cut (fun ω _ => c ω),
    Obj.window_low, Obj.window_high, (a.bits_restrict _ _).1, (a.bits_restrict _ _).2]
  rfl

def Loaded [Arena.Facts] (a : FullBand B t I) (H : Ω → Region) : Prop :=
  a.gain H = a.length + algebraMap ℝ _ (Nat.card I * t.width) * B.coordHi H

lemma gain_chop [Nesting] (a : FullBand B t I) (H : Ω → Region) (c : Ω → ℤ) :
    a.gain H =
      a.gain (fun ω => (H ω).low (c ω)) +
      a.gain (fun ω => (H ω).high (c ω)) := by
  have h := length_chop a H c
  rw [onBand_length, onBand_length, onBand_length,
      B.coordLo_low, B.coordHi_high, B.coordHi_low, B.coordLo_high] at h
  linear_combination h

def UniformBandBounds [Arena.Facts] (a : FullBand B t I) (R : ℝ) : Prop :=
  ∀ H, B.coordLo H ≤ -algebraMap ℝ _ R → algebraMap ℝ _ R ≤ B.coordHi H → Loaded a H

section
variable [Nesting] [Lens]
  {a : FullBand B t I} {R : ℝ} {K : LogScale B.U}
  {H : Ω → Region}

lemma UniformBandBounds.warm (p : UniformBandBounds a R) (tr : B.Trace K)
    (hi : algebraMap ℝ _ R ≤ B.coordLo H) :
    a.onBand H = Obj.anchor _ _ t.u := by
  let k := Digit.place K (-R)
  let W : Ω → Region := fun ω => ⟨min (k ω) (H ω).lo,
    (H ω).hi,(min_le_right _ _).trans (H ω).le⟩
  let c : Ω → ℤ := fun ω => (H ω).lo
  have cold : B.coordLo W ≤ -algebraMap ℝ _ R := by
    rw [← map_neg, ← (B.coord_eq k).mpr (tr.place_at (-R))]
    exact B.coord_mono (.of_forall fun _ => min_le_left _ _)
  have top : (fun ω => (W ω).high (c ω)) = H := by
    ext
    · simp [Region.high, W, c, Region.le]
    · rfl
  have mid : B.coordHi (fun ω => (W ω).low (c ω)) = B.coordLo H := congrArg B.coordLo top
  have up : B.coordHi W = B.coordHi H := rfl
  have q := gain_chop a W c
  rw [p W cold (hi.trans (B.coordLo_le_coordHi H)),
    p (fun ω => (W ω).low (c ω)) cold (mid.symm ▸ hi),
    mid, up, top] at q
  refine Obj.eq_of_length_le (a.band_onBand H).upper (le_of_eq ?_)
  rw [Obj.length_anchor, onBand_length, B.mass_all]
  simp only [Therm.width, map_mul, map_natCast, map_sub] at q ⊢
  linear_combination q

lemma UniformBandBounds.cold (p : UniformBandBounds a R) (tr : B.Trace K)
    (lo : B.coordHi H ≤ -algebraMap ℝ _ R) :
    a.onBand H = Obj.anchor _ _ t.l := by
  let k := Digit.place K R
  let W : Ω → Region := fun ω => ⟨(H ω).lo,max (k ω) (H ω).hi,
    (H ω).le.trans (le_max_right _ _)⟩
  let c : Ω → ℤ := fun ω => (H ω).hi
  have warm : algebraMap ℝ _ R ≤ B.coordHi W := by
    rw [← (B.coord_eq k).mpr (tr.place_at R)]
    exact B.coord_mono (.of_forall fun _ => le_max_left _ _)
  have bot : (fun ω => (W ω).low (c ω)) = H := by
    ext
    · rfl
    · simp [Region.low, W, c, Region.le]
  have mid : B.coordLo (fun ω => (W ω).high (c ω)) = B.coordHi H := congrArg B.coordHi bot
  have q := gain_chop a W c
  rw [p W ((B.coordLo_le_coordHi H).trans lo) warm,
    p (fun ω => (W ω).high (c ω)) (mid.symm ▸ lo) warm, B.coordHi_high,
    bot] at q
  symm
  refine Obj.eq_of_length_le (a.band_onBand H).lower (le_of_eq ?_)
  rw [Obj.length_anchor, onBand_length, B.mass_all, map_mul, map_natCast]
  linear_combination -q

end

-- Compare FullBand.Proof.Nesting.saturation_iff on full bands.
lemma fullEdge [Lens] {a b : FullBand B t I} {H : Ω → Region}
    (s : a.Saturated b) (r : a.Resolved b H) :
    Obj.SaturatedEdge t.l t.u (a.onBand H) (b.onBand H) := by
  have le := onBand_mono H s.le
  refine ⟨a.band_onBand H, b.band_onBand H, le, ?_, ?_⟩
  · rw [Obj.neighbor_iff_of_le le, r, ← Local.iff_of_le s.le]
    exact s.finite
  · rw [r.sq ⟨le_rfl,s.le⟩ ⟨s.le,le_rfl⟩ s.finite, r]
    exact s.sq

lemma loaded_step [BandStepComparison] [DigitBand.CropLaw] {a : FullBand B t I} {j}
    (h : a.StepAt j) {H} (lo : B.coordLo H ≤ B.coord j) (hi : B.coord j ≤ B.coordHi H) :
    Loaded a H := by
  rw [Loaded, h.gain, min_eq_right hi, max_eq_right lo, h.length_coord]
  ring

omit [B.VanishingBatch] in
lemma Loaded.next [Arena.Facts] {a b : FullBand B t I} {H}
    (h : Loaded a H) (r : a.Resolved b H) : Loaded b H := by
  unfold Loaded at h ⊢
  linear_combination resolved_gain.mp r + h

def shiftSlot [Arena.Facts] (a : FullBand B t I) (s : Ω → ℤ) : FullBand B t I :=
  a.dial (fun ω => ((-s ω : ℤ) : ℝ) * Real.log Digit.val)

variable [Numeric]

lemma slot_length (a : FullBand B t I) (s : Ω → ℤ) :
    (shiftSlot a s).length = a.length + algebraMap ℝ _ (Nat.card I * t.width) * B.coord s := by
  rw [shiftSlot, length_dial, mul_comm t.width]
  change _ - _ * B.coord (fun ω => -s ω) = _
  rw [B.coord_neg, mul_neg, sub_neg_eq_add]

lemma slot_band_length (a : FullBand B t I) (s : Ω → ℤ) (H : Ω → Region) :
    ((shiftSlot a s).onBand H).length =
      (a.onBand (fun ω => (H ω).shift (s ω))).length := by
  refine (length_onBand_dial_tick a H (fun ω => -s ω)).trans ?_
  apply congrArg (fun H => (a.onBand H).length)
  simp

lemma resolved_slot {a b : FullBand B t I} (s : Ω → ℤ) {H : Ω → Region}
    (r : a.Resolved b (fun ω => (H ω).shift (s ω))) :
    (shiftSlot a s).Resolved (shiftSlot b s) H := by
  rwa [Resolved, slot_band_length, slot_band_length, slot_length, slot_length,
    add_sub_add_right_eq_sub]

lemma loaded_slot {a : FullBand B t I} (s : Ω → ℤ) {H : Ω → Region}
    (h : Loaded a (fun ω => (H ω).shift (s ω))) :
    Loaded (shiftSlot a s) H := by
  have q := slot_band_length a s H
  rw [onBand_length, onBand_length, h, B.coordHi_shift, B.coordLo_shift] at q
  rw [Loaded, slot_length]
  linear_combination q

end

lemma loaded_cfamily [Core] [StateSpace.TensorFacts] {I : Type} [Fintype I]
    {a : I → ComplexBand B t Unit} {H} (h : ∀ i, Loaded (a i) H) :
    Loaded (cfamily a) H := by
  have q := length_onBand_cfamily a H
  unfold Loaded at h ⊢
  rw [length_cfamily]
  simp only [onBand_length, h, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at q
  simp only [map_mul, map_natCast, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_unit, one_mul, Nat.cast_mul] at q ⊢
  linear_combination q

variable {I : Type} [Fintype I] [DecidableEq I]

lemma cart_unit (d : Ω → I → ℤ) (ω : Ω) : IsUnit (cart d ω) :=
  scaleD_unit (fun i => tick_pos (d ω i))

omit [B.VanishingBatch] in
lemma cart_units (d : Ω → I → ℤ) : ∀ᶠ ω in B.U, IsUnit (cart d ω) :=
  .of_forall (cart_unit d)

lemma cart_act [Stove] (x : ComplexBand B t I) (d : Ω → I → ℤ) :
    x.wire (cart d) = x.act (fun ω => diagonal fun i => tick (-d ω i.1)) := by
  rw [wire_eq_label, label_eq_act]
  apply congrArg (fun g => x.act g)
  funext ω
  let e := fun i => (tick (-d ω i) : ℂ)
  have inv : (cart d ω)⁻¹ = diagonal e :=
    inv_eq_right_inv (by
      unfold cart scaleD
      simp [e, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (tick_pos _).ne'), ← diagonal_one])
  rw [inv, diagonal_transpose]
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> by_cases h : i = j <;>
    simp [realify, diagonal_apply, h, e, -Complex.ofReal_inv]

lemma cart_family [Stove] (x : I → ComplexBand B t Unit) (d : Ω → I → ℤ) :
    (cfamily x).wire (cart d) = cfamily fun i => shiftSlot (x i) (fun ω => d ω i) := by
  unfold cart scaleD
  rw [wire_diagonal_cfamily]
  · refine congrArg _ (funext fun i => ?_)
    simp only [shiftSlot, Int.cast_neg, neg_mul]
    simpa only [← Digit.log_tick_eq, Real.exp_log (tick_pos _)] using!
      wire_positive_scalar (x i) (fun ω => d ω i * Real.log Digit.val)
  · exact .of_forall fun _ _ => Complex.ofReal_ne_zero.mpr (tick_pos _).ne'

end

/-- Library proof environment (solution). -/
class ThermalInput : Prop where
  stove : Stove
  lens : Lens
  nesting : Nesting
  foot : BandStepComparison
  crop : DigitBand.CropLaw

attribute [instance low] ThermalInput.stove ThermalInput.lens ThermalInput.nesting ThermalInput.foot ThermalInput.crop

theorem ThermalInput.of_prerequisites [Stove] [Lens] [Nesting] [BandStepComparison] [DigitBand.CropLaw] : ThermalInput :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

section

variable [Digit] {Ω I : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}

namespace Station

variable [ThermalInput] {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}

def heart (S : Station B t) (I : Type) [Finite I] : ComplexBand B t I :=
  S.const I (0,0)

/-- A station prepared for absolute readings. -/
structure GaugeStepEstimate (S : Station B t) (P : PairGauge) (σ : ℕ → ℝ) : Prop
    extends S.Pitched P σ where
  step : (S.W.node (0,0)).StepAt 0

lemma GaugeStepEstimate.heart_step [Finite I] (h : S.GaugeStepEstimate P σ) : (S.heart I).StepAt 0 :=
  StepAt.cfamily fun _ => h.step

lemma GaugeStepEstimate.node_length (h : S.GaugeStepEstimate P σ)
    {p} (hp : Grid.In S.N p) :
    (S.W.node p).length = algebraMap ℝ _ (t.width * Grid.total p) := by
  have q := h.toCore.length_sub hp (Grid.in_zero _)
  rw [h.step.length_coord, show B.coord 0 = 0 from B.coord_zero] at q
  simpa only [Grid.total, add_zero, Int.cast_zero, sub_zero, mul_zero, neg_zero] using q

variable {L : ℝ} {H : Ω → Region} {d : Ω → I → ℤ}

omit [B.VanishingBatch] [ThermalInput] in
lemma reach (hd : Allowance B d L) (w : S.Window L H) (i : I) :
    B.coordLo (fun ω => (H ω).shift (d ω i)) ≤ -algebraMap ℝ _ (Grid.radius S.N) ∧
    algebraMap ℝ _ (Grid.radius S.N) ≤ B.coordHi (fun ω => (H ω).shift (d ω i)) := by
  rw [B.coordLo_shift, B.coordHi_shift]
  rcases w with ⟨lo,hi⟩
  rw [map_add] at lo hi
  exact ⟨(add_le_add lo (hd i).2).trans (le_of_eq (by abel)),
    (le_of_eq (by abel)).trans (add_le_add hi (hd i).1)⟩

variable [Fintype I] [DecidableEq I]

lemma cart_in {x : ComplexBand B t I} (hx : S.Inside x) (d : Ω → I → ℤ) :
    x.wire (cart d) ∈ Set.Icc ((S.bottom I).wire (cart d)) ((S.top I).wire (cart d)) :=
  ⟨(wire_le_wire (cart_units d)).mpr hx.lo, (wire_le_wire (cart_units d)).mpr hx.hi⟩

lemma Pitched.cart_resolved (h : S.Pitched P σ)
    (hd : Allowance B d L) (w : S.Window L H) :
    ((S.bottom I).wire (cart d)).Resolved ((S.top I).wire (cart d)) H := by
  unfold bottom top const
  rw [cart_family, cart_family]
  exact Resolved.cfamily fun i =>
    resolved_slot _ (h.built.resolved_coord h.trace (reach hd w i).1 (reach hd w i).2)

namespace GaugeStepEstimate

variable (h : S.GaugeStepEstimate P σ)
include h

omit [DecidableEq I] in
lemma heart_luminous : S.Luminous (S.heart I) :=
  h.toReady.bright_const (Grid.in_zero _)

lemma heart_loaded (hd : Allowance B d L) (w : S.Window L H) :
    Loaded ((S.heart I).wire (cart d)) H := by
  unfold Station.heart Station.const
  rw [cart_family]
  apply loaded_cfamily
  intro i
  apply loaded_slot
  apply loaded_step h.step
  · rw [show B.coord 0 = 0 from B.coord_zero]
    exact (reach hd w i).1.trans (neg_nonpos.mpr (algebraMap_nonneg
      _ (Grid.radius_nonneg _)))
  · rw [show B.coord 0 = 0 from B.coord_zero]
    exact le_trans (algebraMap_nonneg _ (Grid.radius_nonneg _)) (reach hd w i).2

lemma cart_loaded (hd : Allowance B d L)
    {x : ComplexBand B t I} (hx : S.Inside x) :
    UniformBandBounds (x.wire (cart d)) (Grid.radius S.N + L) := by
  intro H lo hi
  exact (h.heart_loaded hd ⟨lo,hi⟩).next
    ((h.cart_resolved hd ⟨lo,hi⟩).sub
      (cart_in h.heart_luminous.toInside d) (cart_in hx d))

lemma pure_heart (d : Ω → I → ℤ) (H : Ω → Region) :
    (((S.heart I).wire (cart d)).onBand H).PureOn t.l t.u := by
  rw [cart_act, onBand, restrict_tick]
  let e (ω : Ω) := ((H ω).all (I × Bool)).slide (-(fun i => -d ω i.1))
  have q := (Scale.QuasiAdditiveEquiv.addEquiv (s := B.toScale) e).symm
  exact (h.heart_step.restrict_pureOn _).relabel q

lemma pure_cart (hd : Allowance B d L) (w : S.Window L H) {x : ComplexBand B t I}
    (hx : S.Luminous x) : ((x.wire (cart d)).onBand H).PureOn t.l t.u := by
  have r := h.cart_resolved hd w
  have bot := cart_in (I := I) (h.bright_const base_in).toInside d
  have aux {y} (hy : S.Luminous y) :
      Obj.SaturatedEdge t.l t.u (((S.bottom I).wire (cart d)).onBand H)
        ((y.wire (cart d)).onBand H) :=
    fullEdge ((saturated_wire (cart_units d) _ _).mpr hy.sat)
      (r.sub bot (cart_in hy.toInside d))
  rw [← (aux hx).pure_iff, (aux h.heart_luminous).pure_iff]
  exact h.pure_heart d H

lemma cart_read (hd : Allowance B d L) (w : S.Window L H)
    {x : ComplexBand B t I}
    (hx : x ∈ Set.Icc ((S.bottom I).wire (cart d)) ((S.top I).wire (cart d)))
    {g : Ω → Matrix I I ℂ}
    (c : Clear S.K (matrixGerm B.U (fun ω => (cart d ω)⁻¹ * g ω * cart d ω))) :
    x.sq (x.wire g) = (x.onBand H).sq ((x.wire g).onBand H) := by
  let D := matrixGerm B.U (cart d)
  let G := matrixGerm B.U g
  have u : IsUnit D := isUnit_flicker.mpr (cart_units d)
  rw [matrixGerm_mul, matrixGerm_mul, flicker_inv] at c
  let A := D⁻¹ * G * D
  have comm : D * A = G * D := by
    unfold A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matR u, Matrix.one_mul]
  have v : IsUnit G := by
    have q : IsUnit (G * D) := comm ▸ u.mul (show IsUnit A from c.unit)
    exact isUnit_of_mul_isUnit_left q
  have f {p} (hp : Grid.In S.N p) :
      ((S.const I p).wire (cart d)).wire g = (S.const I p).wire (cart d) := by
    rw [← jack_flicker v, ← jack_flicker u, ← jack_mul v u,
      ← comm, jack_mul u (show IsUnit A from c.unit), h.fix c hp]
  have v' : ∀ᶠ ω in B.U, IsUnit (g ω) := isUnit_flicker.mp v
  have hgx : x.wire g ∈ Set.Icc ((S.bottom I).wire (cart d)) ((S.top I).wire (cart d)) :=
    ⟨(f base_in).ge.trans ((wire_le_wire v').mpr hx.1),
      ((wire_le_wire v').mpr hx.2).trans (f summit_in).le⟩
  have s := (saturated_wire (cart_units d) _ _).mpr (h.bright_top (I := I)).sat
  exact ((h.cart_resolved hd w).sq hx hgx (s.finite.of_mem hx hgx)).symm

lemma freight (hd : Allowance B d L) (w : S.Window L H) :
    S.Freight d H where
  resolved := h.cart_resolved hd w
  read hx _ c := h.cart_read hd w hx c
  pure X := h.pure_cart hd w (h.bright_total X)
  size := by
    rw [bottom, h.cart_loaded hd (h.bright_const base_in).toInside H w.1 w.2]
    unfold Station.const
    rw [cart_family, length_cfamily]
    simp_rw [slot_length, h.node_length base_in, Finset.mul_sum]
    simp [Grid.total, Nat.card_eq_fintype_card]
    rw [map_ofNat]
    rw [mul_assoc (↑(Fintype.card I) : Ht B.U), mul_assoc (↑(Fintype.card I) : Ht B.U),
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Scale.coordHi, Scale.coord, ceilR, rung]
    ring

lemma porter (hd : Allowance B d L) : S.BandTransport d L where
  cart_unit := cart_unit d
  freight := fun {_} w => h.freight hd w
  warm hx _ high := by
    refine le_antisymm (FullBand.band_onBand ..).upper ?_
    have q := (h.cart_loaded hd (h.bright_const base_in).toInside).warm h.trace high
    exact q.ge.trans (onBand_mono _ hx)

end GaugeStepEstimate
end Station
end

-- Compare HodgeBounds.IntegerWire for real integral gates.
lemma realify_int_of_CInt {I : Type} {g : Matrix I I ℂ} (h : ∀ i j, HasIntegralCoordinates (g i j)) :
    ∃ m : Matrix (I × Bool) (I × Bool) ℤ, m.map (Int.castRingHom ℝ) = realify g := by
  have e : ∀ i j, ∃ n : ℤ, realify g i j = n := by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩
    · exact (h i j).1
    · obtain ⟨b,b'⟩ := (h i j).2
      exact ⟨-b, by simp [realify,b']⟩
    · exact (h i j).2
    · exact (h i j).1
  choose m hm using e
  exact ⟨of m, Matrix.ext fun i j => (hm i j).symm⟩

lemma GaussianUnimodular.label {I : Type} [Fintype I] [DecidableEq I] {g : Matrix I I ℂ} (h : GaussianUnimodular g) :
    ∃ m : Matrix (I × Bool) (I × Bool) ℤ,
      IsUnit m.det ∧ m.map Int.cast = realify ((g⁻¹)ᵀ) := by
  obtain ⟨m,hm⟩ := realify_int_of_CInt (g := (g⁻¹)ᵀ) (fun i j => (h.2 j i).2)
  obtain ⟨n,hn⟩ := realify_int_of_CInt (g := gᵀ) (fun i j => (h.2 j i).1)
  refine ⟨m,(isUnit_iff_isUnit_det _).mp (.of_mul_eq_one_right n ?_), hm⟩
  apply Matrix.map_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective)
  dsimp only
  rw [Matrix.map_mul, hn, hm, ← realify_mul, ← transpose_mul, matL h.1, transpose_one,
    realify_one, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]

theorem GridTransportLaws.of_prerequisites [ThermalInput] : GridTransportLaws where
  toFacts := inferInstance
  porter h step _ _ _ _ _ hd := Station.GaugeStepEstimate.porter ⟨h,step⟩ hd
  gate g hg := by
    choose m hm he using fun ω => (hg ω).label
    refine ⟨m,hm,he,fun t x H => ?_⟩
    rw [wire_eq_label, label_eq_act, ← funext he]
    exact onBand_int x H m hm

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
