module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.Obstruction
import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.MeasurementContrasts
import OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds.FilteredRowReduction
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MeasurementScales
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.SubmoduleValuation

/-!
# Length bounds for restricted filtrations

Restrict the filtration along an integral injection that splits compatibly
with the weights. The lower bound uses frames over two residue fields to turn
layer ranks into counts. The upper bound keeps the ranks from a third
reduction on those layers where the coordinates split. The two resulting
frames may differ.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Specialization LocalJets MatrixModels Matrix

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Weighted split injection. -/
structure Weighted (w : I → ℕ) (v : J → ℕ) (M : Matrix I J ℤ) : Prop where
  forward : PreservesWeights v w M
  split : ∃ L : Matrix J I ℤ, L * M = 1 ∧ PreservesWeights w v L

variable {w : I → ℕ} {v : J → ℕ} {M : Matrix I J ℤ}

omit [DecidableEq I] in
lemma Weighted.injective (h : Weighted w v M) (R : Type) [CommRing R] :
    Function.Injective (intMatrixCast R M).mulVecLin := by
  obtain ⟨L, hs, -⟩ := h.split
  apply Function.LeftInverse.injective (g := (intMatrixCast R L).mulVecLin)
  intro x
  change _ *ᵥ (_ *ᵥ x) = _
  rw [mulVec_mulVec, intMatrixCast_mul_eq_one _ hs, one_mulVec]

variable {ι : Type}

section Frames

variable {u : Ultrafilter ι} {K S : LogScale u} {a : WeightScale K}
variable {N D : ℕ} {X : Profile u I}

/-- Both filtrations bounded by D. -/
def Depth (D : ℕ) (X : Profile u I) : Prop :=
  (∀ i, X.act.degree i ≤ D) ∧ (∀ i, X.dorm.degree i ≤ D)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma glow_const (M : Matrix I J ℤ) :
    (matrixGerm u (fun _ => M)).map (glow u) = intMatrixCast _ M := by
  rw [matrixGerm_const, Matrix.map_map]
  change M.map ⇑((glow u).comp (constGerm u)) = _
  rw [RingHom.ext_int ((glow u).comp (constGerm u)) (Int.castRingHom _)]

lemma RealizesLayerRanks.bound {F : Type} [Field F] {p : RZ.Place (UltraGerm u ℂ) F}
    {A : Frame I (UltraGerm u ℂ)} {B : Frame J (UltraGerm u ℂ)} (h : RealizesLayerRanks p A M B)
    (b : ∀ i, A.degree i ≤ D) : ∀ j, B.degree j ≤ D := by
  intro j
  obtain ⟨i, eq⟩ := h.inherits j
  exact eq ▸ b i

omit [Fintype J] [DecidableEq I] in
lemma Weighted.fwd (h : Weighted w v M) : PreservesWeights v w (matrixGerm u (fun _ => M)) := by
  rw [matrixGerm_const]
  exact h.forward.map' _ (map_zero _)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma sub_const (r : LogScale u) (M : Matrix I J ℤ) :
    r.All .sub (matrixGerm u (fun _ => M)) :=
  fun i j => r.sub_const (M i j)

lemma lower_profile (mid : IntermediateScale K S)
    (hX : X.ScaledTame a S N) (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    ∃ Y : Profile u J, Y.wt = v ∧ Y.ScaledTame a S N ∧
      RealizesLayerRanks (moderatePlace K) X.act M Y.act ∧ RealizesLayerRanks (LocalJets.subexponentialPlace S) X.dorm M Y.dorm ∧
      Y.Arrow K S X (matrixGerm u (fun _ => M)) := by
  have fog (x : UltraGerm u ℂ) (hx : K.log.Mild x) : x ∈ (LocalJets.subexponentialPlace S).dom :=
    (mem_subexponentialPlace S).mpr (hx.stepUp mid.lower)
  have flare (x : UltraGerm u ℂ) (hx : S.Mild x) : x ∈ (moderatePlace K).dom :=
    (mem_moderatePlace K).mpr (hx.stepUp mid.upper).toMild
  obtain ⟨L, hs, -⟩ := h.split
  obtain ⟨U, rU, gU, hU⟩ := lower_frame (moderatePlace K) X.act a v hs
    (fun _ hx => flare _ (hx.stepUp mid.lower).toMild)
    (fun i j => flare _ (hX.act.val i j)) (fun i j => flare _ (hX.act.rev i j))
  obtain ⟨V, rV, gV, hV⟩ := lower_frame (LocalJets.subexponentialPlace S) X.dorm a v hs fog
    (fun i j => fog _ (hX.mild.val i j)) (fun i j => fog _ (hX.mild.rev i j))
  refine ⟨⟨v, U, V⟩, rfl, ?_, rU, rV, ?_⟩
  · exact ⟨hv, rU.bound hX.act_le, rV.bound hX.dorm_le,
      ((a.mild_of_dress v gU).stepUp mid.lower).toMild, gV⟩
  · refine ⟨sub_const _ _, h.fwd, ?_, ?_⟩
    · intro i j hij
      rw [glow_const]
      exact (moderatePlace_maps_zero K).mp (hU i j hij)
    · intro i j hij
      rw [glow_const]
      exact (subexponentialPlace_maps_zero S).mp (hV i j hij)

lemma arrow_flat {A : Frame I (UltraGerm u ℂ)} {B : Frame J (UltraGerm u ℂ)}
    (h : A.degree = fun _ => 0) {P : Matrix I J (UltraGerm u ℂ)} : B.Arrow A P := by
  intro i j hij
  rw [h] at hij
  dsimp at hij
  omega

lemma upper_profile (hX : X.ScaledTame a S N)
    (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    ∃ (Y : Profile u J) (Z : Profile u I),
      Y.wt = v ∧ Y.ScaledTame a S N ∧ Z.ScaledTame a S N ∧
      RealizesLayerRanks (moderatePlace S) X.act M Y.act ∧ (∀ j, Y.dorm.degree j = 0) ∧
      X.Arrow K S Z 1 ∧ Y.Inj K S Z (matrixGerm u (fun _ => M)) := by
  obtain ⟨L, hs, hw⟩ := h.split
  obtain ⟨B, rB, gB, d, hd, aB, ret⟩ := upper_frame X.act hX.act hs
  let Y : Profile u J := ⟨v, B, ⟨fun _ => 0, 1⟩⟩
  let Z : Profile u I := ⟨X.wt, regrade X.act d, regrade X.dorm (fun _ => 0)⟩
  refine ⟨Y, Z, rfl, ?_, ?_, rB, fun _ => rfl, ?_, ?_⟩
  · refine ⟨hv, rB.bound hX.act_le, fun _ => Nat.zero_le _, gB, ?_⟩
    change K.log.Guard .sub (a.dress v 1)
    rw [WeightScale.dress, mul_one, inv_mul_cancel]
    exact LogScale.Guard.one
  · exact ⟨hX.wt_le, fun i => (hd i).trans (hX.act_le i),
      fun _ => Nat.zero_le _, hX.act, hX.dorm⟩
  · refine Profile.Arrow.strict LogScale.All.sub_one ShiftGE.one ?_ (arrow_flat rfl)
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact arrow_regrade X.act hd
  · refine ⟨?_, ?_, ?_⟩
    · refine Profile.Arrow.strict (sub_const _ _) h.fwd ?_ (arrow_flat rfl)
      rw [glow_const]
      exact aB
    · rw [glow_const]
      exact ret
    · rw [glow_const]
      refine ⟨intMatrixCast _ L, intMatrixCast_mul_eq_one _ hs, ?_, hw.map' _ (map_zero _), arrow_flat rfl⟩
      rw [← glow_const]
      exact (sub_const _ L).glow

end Frames

/-! ## Length estimates -/

omit [DecidableEq I] in
lemma layers {D : ℕ} (f : ℕ → ℝ) (h0 : f 0 = 0)
    {d : I → ℕ} (hd : ∀ i, d i ≤ D) :
    ∑ i, f (d i) = ∑ k ∈ Finset.range D, (f (k+1) - f k) * countAboveDegree d k := by
  calc
    _ = ∑ i, ∑ k ∈ Finset.range D, (if k < d i then f (k+1) - f k else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : {k ∈ Finset.range D | k < d i} = Finset.range (d i) := by
        ext
        simp only [Finset.mem_filter, Finset.mem_range]
        have := hd i
        omega
      rw [← Finset.sum_filter, this, Finset.sum_range_sub, h0, sub_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, countAboveDegree,
        Fintype.card_subtype, mul_comm]

/-- Price given a schedule of charges per layer. -/
def price (r D : ℕ) (w : I → ℕ) (charge : ℕ → ℝ) : ℝ :=
  2 * ((∑ i, ((r : ℝ) + w i)) - ∑ k ∈ Finset.range D, charge k)

omit [DecidableEq I] in
lemma price_le {r D : ℕ} {f g : ℕ → ℝ} (h : ∀ k < D, g k ≤ f k) :
    price r D w f ≤ price r D w g :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))))
    (by norm_num)

open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth

variable [StateSpace.Facts] {B : ScaledFamily ι} {K S : LogScale B.U} {a : WeightScale K}
variable {N r D : ℕ} {η : ℝ}
variable (m : Measurement B K S N r η) {X : Profile B.U I}

def delta (k : ℕ) : ℝ := m.a (k+1) - m.a k

lemma length_eq_price (hX : X.ScaledTame a S N) (hd : Depth D X) :
    (m.x X).length.toReal =
      price r D X.wt (fun k =>
        delta m k * countAboveDegree X.act.degree k + (1 - delta m k) * countAboveDegree X.dorm.degree k) := by
  let f (k : ℕ) := (k : ℝ) - m.a k
  have df (k : ℕ) : f (k+1) - f k = 1 - delta m k := by
    dsimp [delta, f]
    push_cast
    ring
  have sumd := layers f (by simp [f, m.a_zero]) hd.2
  simp_rw [df] at sumd
  rw [m.lengthDial hX, RealGerm.toReal_ofReal]
  unfold Profile.degreeSum price
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    layers m.a m.a_zero hd.1, sumd,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold delta
  ring

variable (fit : Fits B K N r)
variable (L : ℕ) [Fact L.Prime] [HasSubmoduleCharts]

include fit

/-- Lower estimate via restriction. -/
lemma price_le_valAt (hX : X.ScaledTame a S N) (hd : Depth D X)
    (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    price r D v (fun k =>
        delta m k * scores (moderatePlace K) X.act M k +
          (1 - delta m k) * scores (LocalJets.subexponentialPlace S) X.dorm M k)
      ≤ valAt (L := L) (m.x X) (fun _ => (intMatrixCast _ M).mulVecLin.range) := by
  obtain ⟨Y, wy, hY, ca, cd, arr⟩ := lower_profile m.midscale hX h hv
  have dy : Depth D Y := ⟨ca.bound hd.1, cd.bound hd.2⟩
  have cost := length_eq_price m hY dy
  simp_rw [ca.counts, cd.counts, wy] at cost
  rw [← cost]
  exact fit.width.length_le_of_injective (.of_forall fun _ => h.injective _)
    (m.bandDial hY) (m.bandDial hX)
    (fit.maps_approximateAction_of_scaled L m hY hX (arr.dial a))

/-- Upper estimate via restriction. -/
lemma valAt_le_price (hX : X.ScaledTame a S N) (hd : Depth D X)
    (h : Weighted X.wt v M) (hv : ∀ j, v j ≤ N) :
    valAt (L := L) (m.x X) (fun _ => (intMatrixCast _ M).mulVecLin.range)
      ≤ price r D v (fun k => delta m k * scores (moderatePlace S) X.act M k) := by
  obtain ⟨Y, Z, wy, hY, hZ, ca, flat, arr, inj⟩ := upper_profile hX h hv
  have dy : Depth D Y := ⟨ca.bound hd.1, fun j => (flat j).trans_le (Nat.zero_le _)⟩
  have noDorm k : countAboveDegree Y.dorm.degree k = 0 := by
    simp [countAboveDegree, flat]
  have cost := length_eq_price m hY dy
  simp only [ca.counts, noDorm, Nat.cast_zero, mul_zero, add_zero, wy] at cost
  apply le_trans (fit.width.valAt_mono_left (m.leDial hX hZ (arr.dial a)) _)
  rw [← cost, ← fit.matrixPreimage_of_scaled L m hY hZ inj]
  exact (fit.width.length_matrixPreimage_of_injective (.of_forall fun _ => h.injective _)
    (m.bandDial hZ)).ge

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds

/-! ## Application to the rig and final obstruction -/
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Specialization LocalJets MatrixModels Matrix FilteredTestSystem

variable (r : FilteredTestSystem) (E : ℕ) (t : Test)

abbrev slotWt : r.Keys t → ℕ := fun j => r.shape.weight E j.val

lemma parent_weight (i) :
    r.shape.weight E (r.parent i) = r.shape.weight E i := by
  rcases i with _ | (_ | _) <;> rfl

lemma weighted_mat :
    Weighted (r.shape.weight E) (slotWt r E t) (r.mat t ℤ) where
  forward := by
    intro i j hij
    have h : r.shape.weight E i ≠ r.shape.weight E j.val := by
      dsimp [slotWt] at hij
      omega
    have h₁ : i ≠ j.val := fun e => h (congrArg _ e)
    have h₂ : r.parent i ≠ j.val := fun e => h (by rw [← e, parent_weight])
    simp [mat, h₁, h₂]
  split := by
    refine ⟨of (fun j i => if j.val = i then 1 else 0), ?_, ?_⟩
    · ext
      simp [mul_apply, row_project, Matrix.one_apply]
    · intro i j hij
      rw [of_apply, ite_eq_right]
      rintro rfl
      dsimp [slotWt] at hij
      omega

lemma zmat_mat (F : Type) [Ring F] :
    intMatrixCast F (r.mat t ℤ) = r.mat t F := r.mat_map _ _

lemma nAbove_sum {I J : Type} [Fintype I] [Fintype J] (d : I ⊕ J → ℕ) (k : ℕ) :
    countAboveDegree d k = countAboveDegree (fun i => d (.inl i)) k + countAboveDegree (fun j => d (.inr j)) k := by
  simp only [countAboveDegree, Fintype.card_subtype]
  simpa only [Finset.sum_boole, Nat.cast_id] using
    Fintype.sum_sum_type (fun i => if k < d i then 1 else (0 : ℕ))

lemma count_grade (k : ℕ) :
    (countAboveDegree r.shape.grade k : ℝ) = r.pinCount k + r.outCount k := by
  have low : countAboveDegree (fun i => r.shape.grade (r.tag i)) k = 0 := by
    simp [countAboveDegree, grade_tag]
  rw [nAbove_sum, nAbove_sum, low, zero_add, Nat.cast_add, add_comm]
  rfl

lemma top_target (r₀ : ℕ) (Δ : ℕ → ℝ) :
    target r (fun i => r.shape.weight E i) r₀ Δ .Top =
      price r₀ r.R (r.shape.weight E) (fun k => fee r Δ k .Top) := by
  have h : raw r (fun i => r.shape.weight E i) r₀ .Top =
      ∑ i, ((r₀ : ℝ) + r.shape.weight E i) := by
    unfold raw
    symm
    exact Finset.sum_subtype _ (fun _ => iff_of_true (Finset.mem_univ _) rfl) _
  rw [target, h]; rfl

lemma flip_lt {R k : ℕ} (hk : k < R) : R - 1 - k < R := by omega
lemma flip_flip {R k : ℕ} (hk : k < R) : R - 1 - (R - 1 - k) = k := by omega

lemma upper_info (ht : t ≠ .Top) (hl : t.lower = false) :
    t.arc = false ∧ ∀ i, r.bound false t i = 0 := by
  cases t <;> simp only [Test.lower] at hl <;>
    simp_all [Test.arc, bound]

lemma trace_scores {ι : Type} {u : Ultrafilter ι} {F : Type} [Field F]
    (p : RZ.Place (UltraGerm u ℂ) F)
    {A : Frame r.Wire (UltraGerm u ℂ)} (ha : A.degree = r.shape.grade)
    (ht : t ≠ .Top) {slot : Slot} (hl : t.lower = slot.lower)
    (h : r.TraceRankBounds t.arc slot (A.coor.map p.eval)) {k} (hk : k < r.R) :
    let x := (scores p A (r.mat t ℤ) k : ℝ)
    let y := r.bound slot.active t (r.R - 1 - k)
    if slot.lower then x ≤ y else y ≤ x := by
  dsimp only
  rw [scores, ha, zmat_mat]
  have hr := h t ht rfl hl _ (flip_lt hk)
  rw [hl, FilteredTestSystem.rank, flip_flip hk] at hr
  exact hr

/-- Read off the layer ranks and finish by contrast. -/
public theorem Obstruction.of_submoduleCharts [HasSubmoduleCharts] : Obstruction := by
  intro _ p _ j r s L _ hh hn space E B X cap tame ready
  have dep (arc) : Depth r.R (X arc) :=
    ⟨r.shape.grade_le, r.shape.grade_le⟩
  have Δ : ∀ k < r.R, j.d.clock.activity ≤ delta s.m k ∧ delta s.m k ≤ 1 :=
    fun k hk => s.m.inc k (by omega)
  have nn (k) (hk : k < r.R) := j.d.clock.activity_pos.le.trans (Δ k hk).1
  refine not_feasible r (fun i => r.shape.weight E i) s.R (delta s.m)
    (fun _ => Nat.cast_nonneg _) ?_ hh hn Δ space ?_
  · rw [Polylogarithm.Shape.weight_inr, r.grade_pin]
    exact_mod_cast Nat.mul_le_mul_left 10 (Nat.sub_le r.d _)
  intro t
  by_cases ht : t = .Top
  · subst t
    rw [top_target, ite_eq_right (by decide)]
    unfold FilteredTestSystem.measurements
    refine (s.mirrorWidth.valAt_le_length ..).trans ?_
    rw [length_eq_price _ (tame _) (dep _)]
    apply price_le
    intro k hk
    change fee r (delta s.m) k .Top ≤
      delta s.m k * countAboveDegree r.shape.grade k + (1 - delta s.m k) * countAboveDegree r.shape.grade k
    simp only [fee, bound, flip_flip hk, count_grade, le_refl]
  have slotBound : ∀ j, slotWt r E t j ≤ s.N := fun j =>
    (r.shape.weight_le E j.val).trans cap
  have targetPrice :
      target r (fun i => r.shape.weight E i) s.R (delta s.m) t =
      price s.R r.R (slotWt r E t) (fun k => fee r (delta s.m) k t) := rfl
  obtain ⟨flare, fog, window⟩ := ready t.arc
  have ha : (X t.arc).act.degree = r.shape.grade := rfl
  rw [targetPrice]
  split
  · next hl =>
      have low := price_le_valAt s.m s.fits L (tame t.arc) (dep _)
        (weighted_mat r E t) slotBound
      simp_rw [zmat_mat] at low
      refine le_trans ?_ low
      apply price_le
      intro k hk
      unfold fee
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ (nn k hk))
        (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (Δ k hk).2))
      · exact trace_scores r t (moderatePlace s.K) ha ht (slot := .flare) hl flare hk
      · exact trace_scores r t (LocalJets.subexponentialPlace s.S) ha ht (slot := .fog) hl fog hk
  · next hl =>
      have up := valAt_le_price s.m s.fits L (tame t.arc) (dep _)
        (weighted_mat r E t) slotBound
      simp_rw [zmat_mat] at up
      have hl := Bool.eq_false_iff.mpr hl
      obtain ⟨common, free⟩ := upper_info r t ht hl
      refine up.trans (price_le ?_)
      intro k hk
      rw [fee, free, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ (nn k hk)
      exact trace_scores r t (moderatePlace s.S) ha ht (slot := .window) hl (window common) hk

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankBounds
