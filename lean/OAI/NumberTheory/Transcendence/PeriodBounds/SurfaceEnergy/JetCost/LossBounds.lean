module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.RawLoss
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.TotalLoss

/-!
# Leak laws

Builds on the lattice and arrow constructions for presentations, following patterns (e.g.
`Schanuel.Presentation.CellSum` for the brief floats construction).

Outside statement cone (proof step for *Arithmetic estimates* C.28).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Filter Topology

variable {ι : Type} [Sound] {W : Env ι}

/-! ## Lattice level -/

section

open Matrix

variable {d : Bulk ι} {X Y Z X' Y' : Frame ι}

private lemma le_merge (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    y ≤ x.merge y M := (Lat.merge_le.mp le_rfl).2

private lemma arrow_merge (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    x.Arrow (x.merge y M) M := (Lat.merge_le.mp le_rfl).1

lemma loss_nonneg (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    0 ≤ loss x y M :=
  sub_nonneg.mpr (vol_mono (le_merge ..))

lemma loss_zero_iff {x : Lat W d X} {y : Lat W d Y} {M : Mats Y X} :
    loss x y M = 0 ↔ x.Arrow y M :=
  sub_eq_zero.trans Lat.arrow_iff_merge_vol.symm

lemma loss_guard (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    loss x y M = vol x - vol (x.guardAlong y M) := by
  rw [loss, sub_eq_sub_iff_add_eq_add, Lat.defect]

lemma loss_mul (x : Lat W d X) (y : Lat W d Y) (z : Lat W d Z) (M : Mats Y X) (N : Mats Z Y) :
    loss x z (fun i => N i * M i) ≤ loss x y M + loss y z N := by
  let u := x.merge y M
  have e : y ≤ u := le_merge ..
  calc
    _ ≤ loss u z N :=
      sub_le_sub (vol_mono (Lat.merge_le.mpr
        ⟨(arrow_merge ..).comp (arrow_merge ..), le_merge ..⟩)) le_rfl
    _ ≤ _ := by
      have h : y.guardAlong z N ≤ u.guardAlong z N :=
        let k := Lat.le_guardAlong.mp (le_refl (y.guardAlong z N))
        Lat.le_guardAlong.mpr ⟨k.1.trans e, k.2⟩
      rw [loss_guard, loss_guard y, loss, sub_add_sub_cancel]
      exact sub_le_sub le_rfl (vol_mono h)

lemma loss_one (x y : Lat W d X) : loss x y 1 = gap x y := rfl

lemma loss_change (x x' : Lat W d X) (y y' : Lat W d Y) (M : Mats Y X) :
    loss x y M ≤ loss x' y' M + gap x x' + gap y' y := by
  have h := loss_mul x x' y' 1 M
  have k := loss_mul x y' y M 1
  simp only [Pi.one_apply, Matrix.mul_one, Matrix.one_mul, loss_one] at h k
  rw [add_comm _ (gap x x')]
  exact k.trans (add_le_add h le_rfl)

lemma loss_anti_right (x : Lat W d X) (M : Mats Y X) :
    Antitone (fun y => loss x y M) := by
  intro y y' le
  simpa [gap_eq_zero.mpr le] using loss_change x x y' y M

lemma loss_add (x : Lat W d X) (y : Lat W d Y) (M N : Mats Y X) :
    loss x y (M + N) ≤ loss x y M + loss x y N := by
  have e := le_merge x y M
  apply le_trans _ (add_le_add le_rfl (loss_anti_right x N e))
  dsimp only
  rw [add_comm (loss x y M)]
  unfold loss
  rw [sub_add_sub_cancel]
  exact sub_le_sub (vol_mono (Lat.merge_le.mpr
    ⟨((arrow_merge ..).post (le_merge ..)).add (arrow_merge ..), e.trans (le_merge ..)⟩))
    le_rfl

lemma loss_sum (x : Lat W d X) (y : Lat W d Y) (x' : Lat W d X') (y' : Lat W d Y')
    (M : Mats Y X) (M' : Mats Y' X') :
    loss (x.sum x') (y.sum y') (fun i => fromBlocks (M i) 0 0 (M' i)) =
      loss x y M + loss x' y' M' := by
  have h : (x.sum x').merge (y.sum y') (fun i => fromBlocks (M i) 0 0 (M' i)) =
      (x.merge y M).sum (x'.merge y' M') := by
    refine eq_of_forall_ge_iff fun z => ?_
    simp only [Lat.merge_le, Lat.sum_le, Lat.merge_arrow, fromRows_mul, Matrix.one_mul,
      Matrix.zero_mul, ← fromCols_fromRows_eq_fromBlocks, Lat.arrow_cols]
    exact and_and_and_comm
  rw [loss, h, Lat.vol_sum, Lat.vol_sum, add_sub_add_comm]
  rfl

lemma loss_total (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    loss p.lat q.lat M = (p.merge q M).vol - q.vol := by
  rw [loss, ← Rep.merge_lat, Rep.vol_lat, Rep.vol_lat]

end

omit [Sound] in
theorem TotalLossEstimates.of_prerequisites : Sound → TotalLossEstimates := fun h =>
  ⟨h, fun _ _ => {
    total := loss_total
    nonneg := loss_nonneg
    comp := loss_mul
    add := loss_add
    change := loss_change
    sum := loss_sum
  }⟩

/-! ## Easy maps -/

open Matrix

namespace Easy
omit [Sound]
variable {w : ThermalScale ι} {X Y Z : ThermalReg w} {M M' : PMat Y X} {N : PMat Z Y} {r : ℝ}

lemma of (p : ComparableDims w X Y) (h : Fare w M r) : Easy X Y M := ⟨p, _, h⟩

lemma of_floats (h : BoundedSurj w X Y M r) : Easy X Y M := of h.peer h.fare

lemma of_buoys (h : BoundedInj w X Y M r) : Easy X Y M := of h.peer h.fare

lemma one : Easy X X 1 := of (.refl _) Fare.one

lemma zero (p : ComparableDims w X Y) : Easy X Y 0 := of (r := 0) p Fare.zero

lemma mul (k : Easy Y Z N) (h : Easy X Y M) : Easy X Z (fun i => N i * M i) := by
  obtain ⟨_, H⟩ := h.exists_fare
  obtain ⟨_, K⟩ := k.exists_fare
  exact of (h.peer.trans k.peer) (K.mul H)

lemma add (h : Easy X Y M) (k : Easy X Y M') : Easy X Y (M + M') := by
  obtain ⟨r, H⟩ := h.exists_fare
  obtain ⟨s, K⟩ := k.exists_fare
  exact of h.peer ((H.mono (le_max_left r s)).add (K.mono (le_max_right ..)))

lemma neg (h : Easy X Y M) : Easy X Y (-M) := by
  obtain ⟨_, H⟩ := h.exists_fare
  exact of h.peer H.neg

lemma congr (h : Easy X Y M) (e : ∀ᶠ i in w.U, M i = M' i) : Easy X Y M' := by
  obtain ⟨_, H⟩ := h.exists_fare
  exact of h.peer (H.congr e)

lemma exists_fare_nonneg (h : Easy X Y M) : ∃ r, 0 ≤ r ∧ Fare w M r := by
  obtain ⟨r, H⟩ := h.exists_fare
  exact ⟨_, le_max_left 0 r, H.mono (le_max_right ..)⟩

end Easy

section
omit [Sound]
variable {w : ThermalScale ι} {X Y : ThermalReg w} {M : PMat Y X} {r : ℝ}

lemma floats_spill (p : ComparableDims w X Y) (h : Fare w M r) (hr : 0 ≤ r) :
    BoundedSurj w (X.combine Y) Y (fun i => fromCols (M i) 1) r :=
  ⟨p.right.symm, h.fromCols (Fare.one.mono hr),
    (fun _ => fromRows 0 1), fun _ => by rw [fromCols_mul_fromRows]; simp,
    Fare.zero.fromRows (Fare.one.mono hr)⟩

lemma buoys_crop (p : ComparableDims w X Y) (h : Fare w M r) (hr : 0 ≤ r) :
    BoundedInj w X (X.combine Y) (fun i => fromRows 1 (M i)) r :=
  ⟨p.left, (Fare.one.mono hr).fromRows h,
    (fun _ => fromCols 1 0), fun _ => by rw [fromCols_mul_fromRows]; simp,
    (Fare.one.mono hr).fromCols Fare.zero⟩

end

/-! ## CarryBound and crop -/

variable {X Y Z : ThermalReg W.thermalScale} {M M' : PMat Y X} {N : PMat Z Y} {d : Bulk ι}

namespace Easy

lemma spill_val (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    (spill x y M).val = (x.plate h.peer.fits).merge y.val M := by
  obtain ⟨r, hr, H⟩ := h.exists_fare_nonneg
  have p := (floats_spill h.peer H hr).pushes (x.plus y h.peer)
  have e := p.push.symm
  change _ = ((x.plus y h.peer).plate _).push .. at e
  rw [Cell.plus_plate, Cell.plate_self] at e
  exact Classical.epsilon_spec (p := fun z : Cell W Y => ∀ q : ComparableDims W.thermalScale X Y,
    z.val = (x.plate q.fits).merge y.val M) ⟨_, fun _ => e⟩ h.peer

lemma crop_val (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    (crop x y M).val = x.val.guardAlong (y.plate h.peer.back) M := by
  obtain ⟨r, hr, H⟩ := h.exists_fare_nonneg
  have e := ((buoys_crop h.peer H hr).pulls (x.plus y h.peer)).pull.symm
  change _ = ((x.plus y h.peer).plate _).pull .. at e
  rw [Cell.plus_plate, Cell.plate_self] at e
  exact Classical.epsilon_spec (p := fun z : Cell W X => ∀ q : ComparableDims W.thermalScale X Y,
    z.val = x.val.guardAlong (y.plate q.back) M) ⟨_, fun _ => e⟩ h.peer

lemma pushes_spill (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    Pushes (x.plus y h.peer) (spill x y M) (fun i => fromCols (M i) 1) := by
  refine ⟨h.peer.right.symm, fun i => .codiag _, ?_⟩
  change ((x.plus y h.peer).plate _).push .. = _
  rw [Cell.plus_plate, Cell.plate_self, h.spill_val]
  rfl

lemma pulls_crop (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    Pulls (crop x y M) (x.plus y h.peer) (fun i => fromRows 1 (M i)) := by
  refine ⟨h.peer.left, fun i => .graph _, ?_⟩
  change ((x.plus y h.peer).plate _).pull .. = _
  rw [Cell.plus_plate, Cell.plate_self, h.crop_val]
  rfl

lemma spill_plate (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (p : W.Fits Y.bulk d) :
    (spill x y M).plate p = (x.plate (h.peer.fits.trans p)).merge (y.plate p) M := by
  change (spill x y M).val.rescale _ = _
  rw [h.spill_val, Lat.rescale_merge, Cell.rescale_plate]
  rfl

lemma crop_plate (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (p : W.Fits X.bulk d) :
    (crop x y M).plate p = (x.plate p).guardAlong (y.plate (h.peer.back.trans p)) M := by
  change (crop x y M).val.rescale _ = _
  rw [h.crop_val, Lat.rescale_guardAlong, Cell.rescale_plate]
  rfl

lemma spill_le (h : Easy X Y M) {x : Cell W X} {y y' : Cell W Y} :
    spill x y M ≤ y' ↔ Sends x y' M ∧ y ≤ y' := by
  rw [(h.pushes_spill x y).le_iff, sends_cols, ← sends_one]
  rfl

lemma le_crop (h : Easy X Y M) {x x' : Cell W X} {y : Cell W Y} :
    x' ≤ crop x y M ↔ x' ≤ x ∧ Sends x' y M := by
  change x'.val ≤ (crop x y M).val ↔ _
  rw [h.crop_val, Lat.le_guardAlong]
  exact and_congr_right fun _ => ⟨Sends.of_arrow' h.peer, Sends.arrow'⟩

lemma sends_spill (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    Sends x (spill x y M) M := (h.spill_le.mp le_rfl).1

lemma le_spill (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    y ≤ spill x y M := (h.spill_le.mp le_rfl).2

lemma crop_sends (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    Sends (crop x y M) y M := (h.le_crop.mp le_rfl).2

lemma crop_le (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    crop x y M ≤ x := (h.le_crop.mp le_rfl).1

lemma spill_sends_iff (h : Easy X Y M) {x : Cell W X} {y : Cell W Y} {z : Cell W Z} :
    Sends (spill x y M) z N ↔ Sends x z (fun i => N i * M i) ∧ Sends y z N := by
  rw [(h.pushes_spill ..).sends_iff]
  simp only [Matrix.mul_fromCols, Matrix.mul_one, sends_cols]

lemma sends_crop_iff (k : Easy Y Z N) {x : Cell W X} {y : Cell W Y} {z : Cell W Z} :
    Sends x (crop y z N) M ↔ Sends x y M ∧ Sends x z (fun i => N i * M i) := by
  refine ⟨fun s => ⟨s.post (k.crop_le ..), s.trans (k.crop_sends ..)⟩, ?_⟩
  rintro ⟨s, t⟩
  refine ⟨s.peer, ?_⟩
  rw [k.crop_val, Lat.arrow_guardAlong]
  exact ⟨s.arrow, t.plate _⟩

lemma spill_shift (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (r : ℝ) :
    spill (shift x r) (shift y r) M = shift (spill x y M) r :=
  (h.pushes_spill ..).unique (Cell.plus_shift x y h.peer r ▸ (h.pushes_spill x y).shift r)

lemma crop_shift (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (r : ℝ) :
    crop (shift x r) (shift y r) M = shift (crop x y M) r :=
  (h.pulls_crop ..).unique (Cell.plus_shift x y h.peer r ▸ (h.pulls_crop x y).shift r)

lemma spill_mono (h : Easy X Y M) {x x' : Cell W X} {y y' : Cell W Y}
    (hx : x ≤ x') (hy : y ≤ y') :
    spill x y M ≤ spill x' y' M :=
  (h.pushes_spill ..).mono (h.pushes_spill ..) (Cell.plus_mono _ hx hy)

lemma crop_mono (h : Easy X Y M) {x x' : Cell W X} {y y' : Cell W Y}
    (hx : x ≤ x') (hy : y ≤ y') :
    crop x y M ≤ crop x' y' M :=
  (h.pulls_crop ..).mono (h.pulls_crop ..) (Cell.plus_mono _ hx hy)

lemma spill_congr (h : Easy X Y M) (x : Cell W X) (y : Cell W Y)
    (e : ∀ᶠ i in W.U, M i = M' i) : spill x y M = spill x y M' := by
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [h.spill_le, (h.congr e).spill_le]
  exact and_congr ⟨fun s => s.congr' e, fun s => s.congr' (e.mono fun _ => Eq.symm)⟩ Iff.rfl

lemma crop_congr (h : Easy X Y M) (x : Cell W X) (y : Cell W Y)
    (e : ∀ᶠ i in W.U, M i = M' i) : crop x y M = crop x y M' := by
  refine eq_of_forall_le_iff fun _ => ?_
  rw [h.le_crop, (h.congr e).le_crop]
  exact and_congr Iff.rfl ⟨fun s => s.congr' e, fun s => s.congr' (e.mono fun _ => Eq.symm)⟩

lemma spill_push (h : Easy X Y M) {x : Cell W X} {z : Cell W Y}
    (g : Pushes x z M) (y : Cell W Y) :
    spill x y M = z ⊔ y :=
  eq_of_forall_ge_iff fun _ => by rw [h.spill_le, sup_le_iff, g.le_iff]

lemma crop_pull (h : Easy X Y M) {z : Cell W X} {y : Cell W Y}
    (g : Pulls z y M) (x : Cell W X) :
    crop x y M = x ⊓ z :=
  eq_of_forall_le_iff fun _ => by rw [h.le_crop, le_inf_iff, g.le_iff]

end Easy

@[simp] lemma spill_one (x y : Cell W X) : spill x y 1 = x ⊔ y :=
  Easy.one.spill_push (.refl x) y

@[simp] lemma crop_one (x y : Cell W X) : crop x y 1 = x ⊓ y :=
  Easy.one.crop_pull (.refl y) x

/-! ## Raw leak calculus -/

lemma liftH_mass (x : Cell W X) (p : W.Fits X.bulk d) :
    liftH (mass d x) = vol (x.plate p) := by rw [Cell.vol_plate, mass, mul_comm]

lemma mass_self (x : Cell W X) : mass X.bulk x = vol x := by simp [mass]

lemma dLeak_self (x : Cell W X) (y : Cell W Y) (M : PMat Y X) :
    dLeak Y.bulk x y M = leak x y M := by simp [dLeak]

lemma dLeak_eq (d : Bulk ι) (x : Cell W X) (y : Cell W Y) (M : PMat Y X) :
    dLeak d x y M = mass d (spill x y M) - mass d y := mul_sub ..

@[simp] lemma leak_one (x y : Cell W X) : leak x y 1 = gap x y := by
  rw [leak, spill_one]; rfl

lemma dLeak_one (d : Bulk ι) (x y : Cell W X) :
    dLeak d x y 1 = W.ratio X.bulk d * gap x y := by rw [dLeak, leak_one]

namespace Easy

lemma liftH_dLeak (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (p : W.Fits Y.bulk d) :
    liftH (dLeak d x y M) = loss (x.plate (h.peer.fits.trans p)) (y.plate p) M := by
  rw [dLeak_eq, map_sub, liftH_mass _ p, liftH_mass _ p, h.spill_plate]
  rfl

lemma dLeak_crop (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (p : W.Fits X.bulk d) :
    dLeak d x y M = mass d x - mass d (crop x y M) := by
  apply (liftH_inj (H := OAI.Analysis.RealGerm W.U)).mp
  rw [h.liftH_dLeak _ _ (h.peer.back.trans p), loss_guard,
    map_sub, liftH_mass _ p, liftH_mass _ p, h.crop_plate]

lemma leak_crop (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    leak x y M = W.ratio X.bulk Y.bulk * (vol x - vol (crop x y M)) := by
  rw [← dLeak_self, h.dLeak_crop _ _ h.peer.fits, mul_sub]
  rfl

lemma leak_nonneg (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) :
    0 ≤ leak x y M := sub_nonneg.mpr (vol_mono (h.le_spill ..))

lemma dLeak_nonneg (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (p : W.Fits Y.bulk d) :
    0 ≤ dLeak d x y M :=
  mul_nonneg p.ratio_nonneg (h.leak_nonneg ..)

lemma leak_zero_iff (h : Easy X Y M) {x : Cell W X} {y : Cell W Y} :
    leak x y M = 0 ↔ Sends x y M := by
  rw [leak, sub_eq_zero]
  refine ⟨fun e => ?_, fun s => congrArg vol (le_antisymm (h.spill_le.mpr ⟨s, le_rfl⟩)
    (h.le_spill ..))⟩
  exact (h.spill_le.mp (eq_of_le_of_vol (h.le_spill ..) e.le).ge).1

lemma dLeak_zero (h : Easy X Y M) {x : Cell W X} {y : Cell W Y} (s : Sends x y M) (d : Bulk ι) :
    dLeak d x y M = 0 := by rw [dLeak, h.leak_zero_iff.mpr s, mul_zero]

lemma dLeak_zero_iff (h : Easy X Y M) {x : Cell W X} {y : Cell W Y}
    (p : W.Fits Y.bulk d) (q : W.Fits d Y.bulk) :
    dLeak d x y M = 0 ↔ Sends x y M := by
  rw [dLeak, mul_eq_zero_iff_left (p.ratio_pos q).ne', h.leak_zero_iff]

lemma dLeak_mul (h : Easy X Y M) (k : Easy Y Z N) (x : Cell W X) (y : Cell W Y) (z : Cell W Z)
    (p : W.Fits Z.bulk d) :
    dLeak d x z (fun i => N i * M i) ≤ dLeak d x y M + dLeak d y z N := by
  apply (liftH_le (H := OAI.Analysis.RealGerm W.U)).mp
  rw [(k.mul h).liftH_dLeak _ _ p, map_add, k.liftH_dLeak _ _ p,
    h.liftH_dLeak _ _ (k.peer.fits.trans p)]
  exact loss_mul ..

lemma leak_mul (h : Easy X Y M) (k : Easy Y Z N) (x : Cell W X) (y : Cell W Y) (z : Cell W Z) :
    leak x z (fun i => N i * M i) ≤ dLeak Z.bulk x y M + leak y z N := by
  simpa only [dLeak_self] using h.dLeak_mul k x y z (W.fits_refl _)

lemma dLeak_add (h : Easy X Y M) (k : Easy X Y M') (x : Cell W X) (y : Cell W Y)
    (p : W.Fits Y.bulk d) :
    dLeak d x y (M + M') ≤ dLeak d x y M + dLeak d x y M' := by
  apply (liftH_le (H := OAI.Analysis.RealGerm W.U)).mp
  rw [(h.add k).liftH_dLeak _ _ p, map_add, k.liftH_dLeak _ _ p, h.liftH_dLeak _ _ p]
  exact loss_add ..

lemma leak_add (h : Easy X Y M) (k : Easy X Y M') (x : Cell W X) (y : Cell W Y) :
    leak x y (M + M') ≤ leak x y M + leak x y M' := by
  simpa only [dLeak_self] using h.dLeak_add k x y (W.fits_refl _)

lemma dLeak_change (h : Easy X Y M) (x x' : Cell W X) (y y' : Cell W Y)
    (p : W.Fits Y.bulk d) :
    dLeak d x y M ≤ dLeak d x' y' M + W.ratio X.bulk d * gap x x' + W.ratio Y.bulk d * gap y' y := by
  rw [← dLeak_one, ← dLeak_one]
  apply (liftH_le (H := OAI.Analysis.RealGerm W.U)).mp
  rw [map_add, map_add, h.liftH_dLeak _ _ p, h.liftH_dLeak _ _ p,
    one.liftH_dLeak x _ (h.peer.fits.trans p), one.liftH_dLeak _ _ p, loss_one, loss_one]
  exact loss_change ..

lemma leak_change (h : Easy X Y M) (x x' : Cell W X) (y y' : Cell W Y) :
    leak x y M ≤ leak x' y' M + W.ratio X.bulk Y.bulk * gap x x' + gap y' y := by
  simpa [dLeak_self] using h.dLeak_change x x' y y' (W.fits_refl _)

lemma leak_mono (h : Easy X Y M) {x x' : Cell W X} {y y' : Cell W Y}
    (hx : x ≤ x') (hy : y' ≤ y) :
    leak x y M ≤ leak x' y' M := by
  simpa [gap_eq_zero.mpr hx, gap_eq_zero.mpr hy] using h.leak_change x x' y y'

lemma leak_dist (h : Easy X Y M) (x x' : Cell W X) (y y' : Cell W Y) :
    |leak x y M - leak x' y' M| ≤ W.ratio X.bulk Y.bulk * dist x x' + dist y y' := by
  have b (x x' : Cell W X) (y y' : Cell W Y) :
      leak x y M - leak x' y' M ≤ W.ratio X.bulk Y.bulk * dist x x' + dist y y' := by
    rw [sub_le_iff_le_add', ← add_assoc, dist_comm y]
    exact (h.leak_change x x' y y').trans (add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (gap_le_dist ..) h.peer.ratio_pos.le))
      (gap_le_dist ..))
  rw [abs_sub_le_iff]
  exact ⟨b .., by rw [dist_comm x, dist_comm y]; apply b⟩

lemma leak_congr (h : Easy X Y M) (x : Cell W X) (y : Cell W Y)
    (e : ∀ᶠ i in W.U, M i = M' i) : leak x y M = leak x y M' := by
  rw [leak, h.spill_congr _ _ e]; rfl

lemma leak_shift (h : Easy X Y M) (x : Cell W X) (y : Cell W Y) (r : ℝ) :
    leak (shift x r) (shift y r) M = leak x y M := by
  rw [leak, h.spill_shift, vol_shift, vol_shift, add_sub_add_right_eq_sub]; rfl

lemma leak_push (h : Easy X Y M) {x : Cell W X} {z : Cell W Y}
    (g : Pushes x z M) (y : Cell W Y) :
    leak x y M = gap z y := by rw [leak, h.spill_push g]; rfl

lemma leak_pull (h : Easy X Y M) {y : Cell W Y} {z : Cell W X}
    (g : Pulls z y M) (x : Cell W X) :
    leak x y M = W.ratio X.bulk Y.bulk * gap x z := by
  rw [h.leak_crop, h.crop_pull g, gap_eq_inf]

lemma leak_le (h : Easy X Y M) {x : Cell W X} {y z : Cell W Y}
    (s : Sends x z M) :
    leak x y M ≤ gap z y := by
  simpa [h.leak_zero_iff.mpr s] using h.leak_change x x y z

lemma gap_spill_le (h : Easy X Y M) (x : Cell W X) (y z : Cell W Y) :
    gap (spill x y M) z ≤ leak x z M + gap y z := by
  let w := spill x (y ⊔ z) M
  have e : spill x y M ⊔ z ≤ w :=
    sup_le (h.spill_mono le_rfl le_sup_left) (le_sup_right.trans (h.le_spill ..))
  calc
    _ ≤ vol w - vol z := sub_le_sub (vol_mono e) le_rfl
    _ = leak x (y ⊔ z) M + gap y z := (sub_add_sub_cancel ..).symm
    _ ≤ _ := add_le_add (h.leak_mono le_rfl le_sup_right) le_rfl

lemma gap_spill (h : Easy X Y M) (x x' : Cell W X) (y y' : Cell W Y) :
    gap (spill x y M) (spill x' y' M) ≤ W.ratio X.bulk Y.bulk * gap x x' + gap y y' :=
  (h.gap_spill_le ..).trans (add_le_add
    (by simpa [h.leak_zero_iff.mpr (h.sends_spill x' y')] using
      h.leak_change x x' (spill x' y' M) (spill x' y' M))
    (gap_anti_right y (h.le_spill ..)))

end Easy

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
