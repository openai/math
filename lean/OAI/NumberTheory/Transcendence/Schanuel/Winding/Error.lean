module

public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basis
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Image
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Radii
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Frame

/-!
# Cost of modifying a seam

First, a general cell-level discrepancy estimate.

Suppose in registers X and Y of comparable dimension we have state pairs
(x,x') and (y,y'). A matrix p from X to Y sends x' to y'; a matrix t
from Y to X sends y to x; and 1 − tp sends x' to x. Then the cost of
growing x to include x' is bounded by the cost of growing y to include y',
with dimension factor. Indeed it is enough to grow x to contain y'
via t. This is the defect identity argument.

So if the situation holds with either ordering of the pair, we control
the full distance between x and x' by that between y and y'
(with square root of the dimension factor).

Apply to operators localized at a seam in a repeated array.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Presentation ShiftedLattice Matrix Filter Circuit
open scoped Kronecker

variable {ι : Type} {W : Env ι} [Sound]

lemma gap_factor_lat {d : Bulk ι} {X Y : Frame ι}
    {x x' : Lat W d X} {y y' : Lat W d Y} {p : Mats Y X} {t : Mats X Y}
    (hp : x'.Arrow y' p) (ht : y.Arrow x t)
    (h : x'.Arrow x (fun i => 1 - t i * p i)) :
    gap x' x ≤ gap y' y := by
  have inj := Lat.merge_le.mp (le_refl (y'.merge x t))
  have inc : x' ≤ y'.merge x t :=
    ((h.post inj.2).add (inj.1.comp hp)).congr (.of_forall fun _ => sub_add_cancel ..)
  have fund : y' ⊓ y ≤ y'.guardAlong x t :=
    Lat.le_guardAlong.mpr ⟨inf_le_left, ht.pre inf_le_right⟩
  rw [gap, gap_eq_inf]
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  exact ((add_le_add (vol_mono (sup_le inc inj.2)) (vol_mono fund)).trans_eq
      (y'.defect x t))

section

variable {X Y : ThermalReg W.thermalScale}
    {x x' : Cell W X} {y y' : Cell W Y} {p : Mats Y.toFrame X} {t : Mats X.toFrame Y}

lemma call_factor (hp : Sends x' y' p) (ht : Sends y x t)
    (h : Sends x' x (fun i => 1 - t i * p i)) {s : ℝ} (hs : 0 ≤ s) :
    call x x' s ≤ call y y' s * W.ratio Y.bulk X.bulk := by
  rw [← liftH_le (H := OAI.Analysis.RealGerm W.U), Cell.liftH_call, ← Cell.call_plate _ _ ht.peer.fits]
  rw [call, call, ← Cell.val_shift, ← Cell.plate_shift]
  have k := (h.mono le_rfl (le_shift x hs)).arrow
  rw [Lat.rescale_self] at k
  exact gap_factor_lat hp.arrow' (ht.shift s).arrow k

open MeasureTheory in
lemma dist_factor
    (ih : Sends x y p) (rh : Sends y x t)
    (ik : Sends x' y' p) (rk : Sends y' x' t)
    (h : Sends x x' (fun i => 1 - t i * p i))
    (k : Sends x' x (fun i => 1 - t i * p i)) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk := by
  rw [Priced.dist_sq, Priced.dist_sq, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine setIntegral_mono_on ((integrable_call ..).add (integrable_call ..))
    (((integrable_call ..).add (integrable_call ..)).mul_const _) measurableSet_Ioi
    (fun s hs => ?_)
  have e := (Set.mem_Ioi.mp hs).le
  exact (add_le_add (call_factor ik rh k e) (call_factor ih rk h e)).trans_eq
    (add_mul ..).symm

/-- Compress displacement under a localized operation. -/
lemma dist_compress {M : Mats X.toFrame X}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hl : ∀ i, Localized (p i) (M i))
    (ih : Sends x y p) (rh : Sends y x (fun i => (p i)ᴴ))
    (h : Pushes x x' M)
    (k : Pushes y y' (fun i => compress (p i) (M i))) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk := by
  have b := (Sends.refl x).sub (ih.trans rh)
  refine dist_factor ih rh ?_ ?_ ?_ ?_
  · exact intertwines h k (fun i => ((hl i).drop (hp i)).symm) ih
  · exact intertwines k h (fun i => (hl i).includeMat (hp i)) rh
  · exact (b.trans h.sends).congr fun i => (hl i).2
  · exact h.out (b.congr fun i => (hl i).1.symm)

end

variable [HasCellAction] [HasInterchange] {A D X : ThermalReg W.thermalScale}

/-- Repeat-state arrow along a map of the repeat register. -/
lemma sends_repeat (e : ComparableDims W.thermalScale A D) {p : Mats D.toFrame A} {b : ℝ}
    (f : Fare W.thermalScale p b) (x : Cell W X) :
    Sends (cellO W A ⊠ x) (shift (cellO W D ⊠ x) b) (fun i => p i ⊗ₖ 1) := by
  rw [← LatticeAction.shift_pack]
  exact (Sends.origin e f).pack_left x

lemma sends_repeat_zero (e : ComparableDims W.thermalScale A D) {p : Mats D.toFrame A}
    (f : Fare W.thermalScale p 0) (x : Cell W X) :
    Sends (cellO W A ⊠ x) (cellO W D ⊠ x) (fun i => p i ⊗ₖ 1) :=
  shift_zero (cellO W D ⊠ x) ▸ sends_repeat e f x

lemma cost_local {p : Mats D.toFrame A} {M} {b r}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hr : 0 < r)
    (hd : Tendsto (fun i => D.dim i / A.dim i) W.U (nhds r))
    (hf : BoundedSurj W.thermalScale (A ◇ X).toReg (A ◇ X).toReg M b)
    (hl : ∀ i, Localized (p i ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (M i))
    {x : Cell W X} {y} (h : Pushes (cellO W A ⊠ x) (y : Cell W (A ◇ X)) M) :
    dist (cellO W A ⊠ x) y ^ 2 ≤ (2 * dist x (cellO W X) + b)^2 * r := by
  let q : Mats (D ◇ X).toFrame (A ◇ X).toFrame := fun i => p i ⊗ₖ 1
  have hq i : q i * (q i)ᴴ = 1 := by
    dsimp only [q]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hp, conjTranspose_one,
      Matrix.mul_one, one_kronecker_one]
  have e : ComparableDims W.thermalScale D A := .of_tendsto hr hd
  have ih := sends_repeat_zero e.symm (.orth hp) x
  have rh : Sends (cellO W D ⊠ x) (cellO W A ⊠ x) (fun i => (q i)ᴴ) :=
    (sends_repeat_zero e (Fare.orth hp).conjTranspose x).congr fun i => by
      rw [show q i = p i ⊗ₖ 1 from rfl, conjTranspose_kronecker, conjTranspose_one]
  have f := boundedSurj_compress (Y := (D ◇ X).toReg) hq hl hf
  obtain ⟨z,k⟩ := f.exists_push (Y := D ◇ X) (cellO W D ⊠ x)
  have ratio : W.ratio (D ◇ X).bulk (A ◇ X).bulk = r := by
    apply tendsto_nhds_unique ih.peer.symm.limit
    refine hd.congr fun i => ?_
    rw [Frame.dim_prod, Frame.dim_prod, mul_div_mul_right _ _ (X.dim_pos i).ne']
  apply (dist_compress hq hl ih rh h k).trans
  rw [ratio]
  have low := displacement k f
  rw [(HasCellAction.wired W).base_pair, dist_pack_left] at low
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg low 2) hr.le

variable {n : ι → ℕ} [∀ i, NeZero (n i)]
variable {r a B : ℝ}

open Pairing

lemma Valid.err_seam {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (thin : Thin W.thermalScale X g n a)
    (ha : 0 < a) (ha' : 2*a ≤ 1) (hn : Tendsto n W.U atTop)
    (x : Cell W X) (hx : dist x (cellO W X) ≤ B) :
    dist (orbit r n g x) (wound r n g x) ^ 2 ≤ 32*a*B^2 := by
  obtain ⟨D,p,hd,hp,hl⟩ := seam thin ha ha' hn r
  obtain ⟨z,k⟩ := (h.boundedSurj_relative n).exists_push (Y := modes W n ◇ X) (motif n x)
  have e := cost_local (D := D.post W) hp (by positivity : 0 < 2*a) hd
    (h.boundedSurj_relative n) hl k
  obtain ⟨y,hy⟩ := (h.boundedSurj_loop n).exists_push (Y := modes W n ◇ X) z
  have u : wound r n g x = y :=
    (h.pushes_wound n x).unique ((k.trans hy).congr fun i => loop_relative r (n i) (g i))
  rw [u, dist_square (h.pushes_orbit n x) hy]
  apply e.trans
  have B0 := dist_nonneg.trans hx
  rw [show 32*a*B^2 = (2*B+(B+B))^2 * (2*a) by ring]
  gcongr

lemma ModeSeries.Tuned.error {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned n ε B a) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : Tendsto n W.U atTop) :
    dist (S.cyclic n) (S.nil n) ≤ 2*ε := by
  have h1 := h.a_pos
  have ha' : 2*a ≤ 1 := by
    have s : 1 ≤ (S.term.size:ℝ) := by exact_mod_cast S.term.size_pos
    have sm : a ≤ a * S.term.size * B^2 :=
      (le_mul_of_one_le_right h1.le s).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one_B))
    linarith only [sm, h.budget, pow_le_pow_left₀ he.le he' 2]
  apply le_of_sq_le_sq _ (by positivity)
  have t : dist (S.cyclic n) (S.nil n) ^ 2 ≤ S.term.size * (32*a*B^2) :=
    reading_error S.term fun i hi =>
      (h.valid i hi).err_seam (h.thin i hi) h1 ha' hn _ (h.bounded i hi)
  linear_combination t + 32*h.budget + 2*sq_nonneg ε

/-! ## Reading the middle -/

open Window
open scoped Matrix.Norms.L2Operator

omit [Sound] [HasCellAction] [HasInterchange] in
lemma norm_slide_le (P m : ℕ) : ‖slide P m‖ ≤ 1 := by
  let h := Nat.le_add_right (P*m) m
  let e : Fin (P*m) → Fin (P*m+m) := fun j => ⟨j.val+m, Nat.add_lt_add_right j.isLt m⟩
  have inj : Function.Injective e :=
    fun _ _ he => Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))
  have eq : slide P m = (1 : Matrix _ _ ℂ).submatrix (Fin.castLE h) e := by
    ext i j
    simp [slide, e, one_apply, Fin.ext_iff]
  rw [eq]
  exact (l2_opNorm_submatrix_le (Fin.castLE_injective _) inj _).trans l2_opNorm_one_le

variable {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

lemma Valid.slide {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (x : Cell W X) :
    Sends (wound r (length P m) g x) (wound r (length P m) g x)
      (fun i => slide P (m i) ⊗ₖ 1) := by
  have s := h.pushes_wound (length P m) x
  have fare : Fare W.thermalScale (fun i => Window.slide P (m i)) 0 :=
    .of_bdd (.of_forall fun i => norm_slide_le P (m i))
  have t := sends_repeat_zero (A := modes W (length P m)) (.refl _) fare x
  apply intertwines s s _ t
  intro i
  exact (slide_mul_wind r (length P m i) (m i) (Window.slide P (m i))
    (fun _ _ => rfl) (g i).val).symm

lemma ModeSeries.Tuned.monotone {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned (length P m) ε B a) :
    Monotone (fun p : Fin P => scan p (S.nil (length P m))) :=
  scan_monotone _ (sends_read _ fun i hi => (h.valid i hi).slide (S.x i))

lemma scan_adjoin {Y : ThermalReg W.thermalScale} (b : Cell W Y)
    (z : Cell W (modes W (length P m) ◇ X)) (p : Fin P) :
    scan p (adjoin z b) = adjoin (scan p z) b :=
  scan_pack p z b

lemma ModeSeries.Tuned.monotone_adjoin {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned (length P m) ε B a) {Y : ThermalReg W.thermalScale} (b : Cell W Y) :
    Monotone (fun p : Fin P => scan p (adjoin (S.nil (length P m)) b)) := by
  intro p q e
  beta_reduce
  rw [scan_adjoin, scan_adjoin, adjoin, adjoin, LatticeAction.le_run, LatticeAction.le_pack_right]
  exact h.monotone e

/-! ## Cyclic reading has the expected phase grid -/

lemma Valid.orbit_grid {g : ∀ i, PolyGate (X i)}
    (h : Valid W.thermalScale X r g B) (x : Cell W X) {Y : ThermalReg W.thermalScale} (b : Cell W Y) :
    Grid n (fun j => Winding.turn r (phases n j) g x ⊠ b) (adjoin (orbit r n g x) b) := by
  let M i (j : Fin (n i)) := (Pairing.eval (r * (sample j : ℂ)) (g i)).val
  have h0 := Grid.constant n (x ⊠ b)
  rw [← adjoin_motif] at h0
  refine h0.pushes (fun i j => M i j ⊗ₖ 1)
    (fun j => (h.pushes_turn (phases n j) x).pack_left b) ?_
  exact adjoin_spin M ((h.pushes_orbit n x).pack_left b)

lemma ModeSeries.Tuned.grid {S : ModeSeries W X} {ε : ℝ}
    (h : S.Tuned n ε B a) {Y : ThermalReg W.thermalScale} (b : Cell W Y) :
    Grid n (fun j => S.point (phases n j) ⊠ b) (adjoin (S.cyclic n) b) :=
  Grid.spectator S.term b fun i hi => (h.valid i hi).orbit_grid (S.x i) b

end OAI.NumberTheory.Transcendence.Schanuel.Winding
