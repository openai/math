module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Flag
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Tail
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.PushPull

/-!
# Window innovation

Input x in `Cell W`, post `beltP P m ◇ X` (mode coordinates).
`scan p x` reads the p-th window, conditioning on the past being zero;
an element in post `rackP m ◇ X`.

* Dimensions, window definition, floor computation
* `scan_flag`: volume decomposition (hence call, L² estimates)
* Monotonicity (both senses)
* Transport and diagonal equivariance

Supports K.4 estimates, K.5 actual readout, and disk design.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Window

open Presentation Matrix Circuit ShiftedLattice
open scoped Kronecker

variable {ι : Type} {w : ThermalScale ι}

abbrev rackP (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (rack m).post w

abbrev beltP (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (belt P m).post w

abbrev aisleP {P : ℕ} (p : Fin P) (m : ι → ℕ) [∀ i, NeZero (m i)] : ThermalReg w :=
  (aisle p m).post w

variable {P : ℕ} [NeZero P] (p : Fin P)
    (m : ι → ℕ) [∀ i, NeZero (m i)]

section Dims

lemma belt_dim (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (i) :
    (belt P m).dim i = P * (rack m).dim i := by
  rw [rack_dim, rack_dim, Nat.cast_mul]

omit [NeZero P] in
lemma span_eq (k : ℕ) : span p k = (P - p.val) * k := by
  rw [Nat.sub_mul]; rfl

omit [NeZero P] in
lemma aisle_dim (i) :
    (aisle p m).dim i = ((P - p.val : ℕ) : ℝ) * (rack m).dim i := by
  rw [rack_dim, rack_dim, span_eq, Nat.cast_mul]

lemma belt_peer (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] :
    ComparableDims w (belt P m) (rack m) :=
  .of_mul (Nat.cast_pos.mpr (NeZero.pos P)) (belt_dim P m)

omit [NeZero P] in
lemma aisle_peer : ComparableDims w (aisle p m) (rack m) :=
  .of_mul (Nat.cast_pos.mpr (Nat.sub_pos_of_lt p.isLt)) (aisle_dim p m)

lemma scan_peer (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (X : ThermalReg w) :
    ComparableDims w (beltP P m ◇ X).toReg (rackP m ◇ X).toReg :=
  (belt_peer P m).prod (.refl _)

lemma scan_ratio (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)] (X : ThermalReg w) :
    w.pace.ratio (beltP P m ◇ X).bulk (rackP m ◇ X).bulk = P := by
  apply tendsto_nhds_unique (scan_peer P m X).limit
  refine tendsto_const_nhds.congr (fun i => ?_)
  symm
  rw [div_eq_iff ((rackP m ◇ X).dim_pos i).ne',
    Frame.dim_prod, Frame.dim_prod, belt_dim, mul_assoc]

lemma boundedInj_cut :
    BoundedInj w (aisle p m) (belt P m) (fun i => cut p (m i)) 0 :=
  .orth ((aisle_peer p m).trans (belt_peer P m).symm) fun _ => cut_iso ..

omit [NeZero P] in
lemma boundedSurj_see :
    BoundedSurj w (aisle p m) (rack m) (fun i => see p (m i)) 0 :=
  .orth (aisle_peer p m) fun _ => see_epi ..

lemma boundedInj_blot (X : ThermalReg w) :
    BoundedInj w (aisleP p m ◇ X).toReg (beltP P m ◇ X).toReg (blot p m X) 0 :=
  (boundedInj_cut p m).kron_one X

omit [NeZero P] in
lemma boundedSurj_read (X : ThermalReg w) :
    BoundedSurj w (aisleP p m ◇ X).toReg (rackP m ◇ X).toReg (read p m X) 0 :=
  (boundedSurj_see p m).kron_one X

end Dims

variable [Sound] {m} {W : Env ι} {X : ThermalReg W.thermalScale}
    (x : Cell W (beltP P m ◇ X))

/-- Condition on the past. -/
def scanTail : Cell W (aisleP p m ◇ X) :=
  (boundedInj_blot p m X).pull x

/-- Condition on the past and forget the future. -/
def scan : Cell W (rackP m ◇ X) :=
  (boundedSurj_read p m X).push (scanTail p x)

lemma scanTail_pulls : Pulls (scanTail p x) x (blot p m X) :=
  (boundedInj_blot p m X).pulls x

lemma scan_pushes : Pushes (scanTail p x) (scan p x) (read p m X) :=
  (boundedSurj_read p m X).pushes (scanTail p x)

lemma scanTail_plate {d} (h : W.Fits (aisleP p m ◇ X).bulk d) :
    (scanTail p x).plate h =
      latTail p (x.plate ((boundedInj_blot p m X).peer.back.trans h)) :=
  ((scanTail_pulls p x).plate h).symm

lemma scan_plate {d} (h : W.Fits (rackP m ◇ X).bulk d) :
    (scan p x).plate h = latRun p (x.plate ((scan_peer P m X).fits.trans h)) := by
  rw [← (scan_pushes p x).plate h, scanTail_plate]; rfl

lemma scan_val :
    (scan p x).val = latRun p (x.plate (scan_peer P m X).fits) := by
  rw [← Cell.plate_self _ (Pace.fits_refl ..), scan_plate]

lemma scan_scale :
    (scan p x).plate (scan_peer P m X).back = latRun p x.val := by
  rw [scan_plate, Cell.plate_self]

lemma scan_mono : Monotone (scan (W := W) (m := m) (X := X) p) :=
  (boundedSurj_read p m X).push_mono.comp (boundedInj_blot p m X).pull_mono

lemma scan_continuous : Continuous (scan (W := W) (m := m) (X := X) p) :=
  (boundedSurj_read p m X).continuous_push.comp (boundedInj_blot p m X).continuous_pull

lemma scan_shift (s : ℝ) : scan p (shift x s) = shift (scan p x) s := by
  unfold scan scanTail
  rw [BoundedInj.pull_shift, BoundedSurj.push_shift]

lemma scan_origin :
    scan p (cellO W (beltP P m ◇ X)) = cellO W (rackP m ◇ X) := by
  unfold scan scanTail
  rw [BoundedInj.pull_origin, BoundedSurj.push_origin]

lemma scan_flag :
    Flag (fun p : Fin P => scan (W := W) (m := m) (X := X) p) where
  mono p := scan_mono p
  map_shift p := scan_shift p
  vol_sum x := by
    rw [← liftH_inj (H := OAI.Analysis.RealGerm W.U), map_sum]
    simp_rw [Cell.liftH_vol, scan_val]
    rw [latRun_vol, Cell.vol_plate,
      show W.ratio _ _ = _ from scan_ratio P m X, mul_comm (vol x)]

lemma scan_monotone (h : Sends x x (fun i => slide P (m i) ⊗ₖ 1)) :
    Monotone (fun q : Fin P => scan q x) := by
  intro a b e
  rw [← Cell.val_le, scan_val, scan_val]
  exact latRun_monotone _ (h.plate (scan_peer P m X).fits) e

lemma scan_antitone (h : Sends x x (fun i => spin P (m i) ⊗ₖ 1)) :
    Antitone (fun q : Fin P => scan q x) := by
  intro a b e
  rw [← Cell.val_le, scan_val, scan_val]
  exact latRun_antitone _ (h.plate (scan_peer P m X).fits) e

lemma scan_sends {Y : ThermalReg W.thermalScale} {y : Cell W Y}
    {M} (h : Sends y x M)
    (hz : ∀ i j b c, j.val < p.val * m i → M i (j,b) c = 0) :
    Sends y (scan p x) (fun i => (M i).submatrix (Prod.map (port p (m i)) id) id) := by
  refine ⟨h.peer.trans (scan_peer P m X), ?_⟩
  rw [scan_val]
  exact latRun_arrow p _ _ (h.plate (scan_peer P m X).fits) hz

lemma scan_natural {Y : ThermalReg W.thermalScale} (q : Fin P)
    (y : Cell W (beltP P m ◇ Y)) {M} (h : Sends x y M)
    {N : Mats (rackP m ◇ Y).toFrame (rackP m ◇ X).toFrame}
    (e : ∀ i, ∃ D : Matrix (aisle q m i × Y i) (aisle p m i × X i) ℂ,
      blot q m Y i * D = M i * blot p m X i ∧
      read q m Y i * D = N i * read p m X i) :
    Sends (scan p x) (scan q y) N := by
  refine ⟨(scan_peer P m X).symm.trans (h.peer.trans (scan_peer P m Y)), ?_⟩
  change ((scan p x).plate _).Arrow _ _
  rw [scan_plate, scan_val]
  exact latRun_natural p _ q _ (h.plate (scan_peer P m Y).fits) e

lemma scan_passive {Y : ThermalReg W.thermalScale} (y : Cell W (beltP P m ◇ Y))
    (U : Mats Y.toFrame X) (h : Sends x y (fun i => 1 ⊗ₖ U i)) :
    Sends (scan p x) (scan p y) (fun i => 1 ⊗ₖ U i) :=
  scan_natural p x p y h fun i => ⟨1 ⊗ₖ U i, by
    simp only [blot, read, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, and_self]⟩

variable {s : ∀ i, (belt P m i × X i) → ℂ}
    (y : Cell W (beltP P m ◇ X))

lemma scan_diagonal_sends (h : Sends x y (fun i => diagonal (s i))) :
    Sends (scan p x) (scan p y)
      (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id)) := by
  refine ⟨.refl _, ?_⟩
  rw [Lat.rescale_self, scan_val, scan_val]
  exact latRun_diagonal_arrow p _ (h.plate (scan_peer P m X).fits)

lemma scan_diagonal (h : Pushes x y (fun i => diagonal (s i))) (hs : ∀ i a, s i a ≠ 0) :
    Pushes (scan p x) (scan p y)
      (fun i => diagonal (s i ∘ Prod.map (port p (m i)) id)) := by
  refine ⟨.refl _, fun i => surj_diagonal (fun _ => hs i _), ?_⟩
  rw [Lat.rescale_self, scan_val, scan_val, ← h.plate (scan_peer P m X).fits]
  exact (latRun_diagonal p _ hs).symm

end OAI.NumberTheory.Transcendence.Schanuel.Window
