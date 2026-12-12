module

public import OAI.NumberTheory.Transcendence.Schanuel.Window.Average
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumTransfer
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellPush
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Winding.Parameters

/-!
# Fourier batches

`Grid n x y` says that after inverse Fourier transform, `y` agrees
with batch samples `x` on the ultrafamily of grids. This module records
rules for building grids and for transferring volume and distance
estimates to a grid.
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Presentation Batch Window Circuit Matrix Filter ShiftedLattice Pairing
open scoped Kronecker

variable {ι : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
variable [Sound]

namespace Presentation.Batch.Tabulates

lemma constant [HasCellAction] (J : Reg ι) (x : Cell W X) :
    Tabulates J (fun _ => x) (cellO W (J.post W) ⊠ x) := by
  obtain ⟨p, hp, ep⟩ := x.small
  rw [Tabulates, Cell.pack_val _ _ (Rep.small_origin ..) hp rfl ep.symm, ← Rep.rescale_lat]
  exact ⟨_, _, laced_repeat J X p _ (fun _ => rfl), fun _ => ep, rfl⟩

lemma pushes {J : Reg ι} {x : Index J → Cell W X} {z : Index J → Cell W Y}
    {y : Cell W ((J.post W).prod X)} {b : Cell W ((J.post W).prod Y)}
    (h : Tabulates J x y)
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ)
    (k : ∀ j, Pushes (x j) (z j) (fun i => M i (j i)))
    (f : Pushes y b (fun i => rowBlockDiagonal (M i))) :
    Tabulates J z b := by
  classical
  let u : Index J := fun _ => Classical.ofNonempty
  have hs (i) (t) : Surj (M i t) := by
    simpa using (k (Function.update u i t)).surj i
  exact h.push (k u).peer.fits M hs f.surj (fun j => (k j).push) f.push

end Presentation.Batch.Tabulates

namespace Winding

variable [HasCellAction]
variable (n : ι → ℕ) [∀ i, NeZero (n i)]

/-- Inverse Fourier gate. -/
abbrev idftG (X : ThermalReg W.thermalScale) : modes W n ◇ X ⇝ modes W n ◇ X :=
  MatrixIso.unitary _ (fun i => (dft (n i))ᴴ)
    (fun i => by rw [conjTranspose_conjTranspose, dft_conjTranspose_mul]) ⨷ idG

lemma idft_motif (x : Cell W X) :
    run (idftG n X) (motif n x) = motif n x := by
  rw [motif, idftG, run_par, run_id, ← Cell.base_eq, MatrixIso.run_unitary_base]

abbrev Coord := Index (rack n)

abbrev phases (j : Coord n) : ι → Circle := fun i => sample (j i)

/-- `y` tabulates `x` in Fourier basis. -/
def Grid (x : Coord n → Cell W X) (y : Cell W (modes W n ◇ X)) : Prop :=
  Tabulates (rack n) x (run (idftG n X) y)

namespace Grid

lemma constant (x : Cell W X) : Grid n (fun _ => x) (motif n x) := by
  rw [Grid, idft_motif]
  exact .constant _ _

variable {n} {x x' : Coord n → Cell W X} {y y' : Cell W (modes W n ◇ X)}

lemma pushes {z : Coord n → Cell W Y} {b : Cell W (modes W n ◇ Y)}
    (h : Grid n x y)
    (M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ)
    (k : ∀ j, Pushes (x j) (z j) (fun i => M i (j i)))
    (f : Pushes y b (fun i => spin (n i) (M i))) :
    Grid n z b := by
  refine Tabulates.pushes h M k ?_
  have g := (Cell.pushes_run (idftG n X) y).inverse (U := fun i => dft (n i) ⊗ₖ 1)
    (fun i => by rw [MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_unitary,
      ← mul_kronecker_mul, dft_mul_conjTranspose, Matrix.mul_one, one_kronecker_one])
  apply ((g.trans f).trans (Cell.pushes_run (idftG n Y) b)).congr
  intro i
  rw [MatrixIso.mat_par, MatrixIso.mat_idG, MatrixIso.mat_unitary, spin]
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, dft_conjTranspose_mul, Matrix.mul_one,
    one_kronecker_one, Matrix.mul_one, ← Matrix.mul_assoc, ← mul_kronecker_mul,
    dft_conjTranspose_mul, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

lemma sup (h : Grid n x y) (k : Grid n x' y') :
    Grid n (fun j => x j ⊔ x' j) (y ⊔ y') := by
  rw [Grid, LatticeAction.run_sup]
  exact Tabulates.sup h k

lemma inf (h : Grid n x y) (k : Grid n x' y') :
    Grid n (fun j => x j ⊓ x' j) (y ⊓ y') := by
  rw [Grid, LatticeAction.run_inf]
  exact Tabulates.inf h k

lemma shift (h : Grid n x y) (s : ℝ) :
    Grid n (fun j => ShiftedLattice.shift (x j) s) (ShiftedLattice.shift y s) := by
  rw [Grid, LatticeAction.run_shift]
  exact Tabulates.shift h s

lemma read {α : Type*} (T : Term α) {x : Coord n → α → Cell W X}
    {y : α → Cell W (modes W n ◇ X)}
    (h : ∀ a ∈ T.support, Grid n (fun j => x j a) (y a)) :
    Grid n (fun j => T.read (x j)) (T.read y) := by
  induction T with
  | leaf a t => exact (h a (by simp)).shift t
  | sup _ _ l r =>
    exact (l fun _ i => h _ (by simp [i])).sup (r fun _ i => h _ (by simp [i]))
  | inf _ _ l r =>
    exact (l fun _ i => h _ (by simp [i])).inf (r fun _ i => h _ (by simp [i]))

lemma strip (h : Grid n x y) (k : Grid n x' y') (hc : Cheap W.toPace (rack n))
    {r : ℝ} (g : ∀ j, Strip (x j) (x' j) r) : Strip y y' r := by
  rw [← LatticeAction.strip_run (idftG n X)]
  exact Tabulates.strip h k hc g

lemma volume (h : Grid n x y) (hc : Cheap W.toPace (rack n)) :
    Mean W.U (rack n) (fun j => vol (x j)) (vol y) := by
  rw [← LatticeAction.vol_run (idftG n X)]
  exact Tabulates.volume h hc

lemma dist_sq_le (h : Grid n x y) (k : Grid n x' y') (hc : Cheap W.toPace (rack n))
    {a : Coord n → ℝ} {b : ℝ} (hm : Mean W.U (rack n) a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) : dist y y' ^ 2 ≤ b := by
  rw [← dist_run (idftG n X)]
  exact Tabulates.dist_sq_le h k hc hm g

end Grid

variable {n}

section
omit [Sound] [HasCellAction]

open MeasureTheory Topology

lemma phase_tendsto (U : Ultrafilter ι) (j : Coord n) :
    Tendsto (phases n j) U (𝓝 (limUnder U (phases n j))) :=
  (U.map _).le_nhds_lim

lemma phase_mean {U : Ultrafilter ι} {f : Circle → ℝ} (hf : Continuous f)
    (hn : Tendsto n U atTop) :
    Mean U (rack n) (fun j => f (limUnder U (phases n j)))
      (∫ z, f z ∂circleMeasure) := by
  refine ⟨(fun i t => f (sample t)), fun j => hf.tendsto _ |>.comp (phase_tendsto U j), ?_⟩
  refine ((sample_mean hf).comp hn).congr fun i => ?_
  rw [rack_dim n]
  rfl

/-- Recenter a circle family by multiplying by a grid point at each index. -/
lemma recenter {U : Filter ι} (hn : Tendsto n U atTop)
    (z : ι → ℂ) {r : ℝ} (hr : 0 < r) (hz : ∀ i, ‖z i‖ = r) :
    ∃ j : Coord n, Tendsto (fun i => z i * (phases n j i : ℂ)) U (𝓝 (r : ℂ)) := by
  have ne i : z i ≠ 0 := norm_ne_zero_iff.mp ((hz i).trans_ne hr.ne')
  let f : ι → Circle := fun i => ⟨(r : ℂ) / z i, by
    change (r : ℂ) / z i ∈ Metric.sphere 0 1
    simp [hz, abs_of_pos hr, hr.ne']⟩
  choose j hj using fun i => sample_net (NeZero.pos (n i)) (f i)
  refine ⟨j, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h : Tendsto (fun i => r * (8 / (n i:ℝ))) U (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).comp hn).const_mul r
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  have e : z i * (f i : ℂ) = r := mul_div_cancel₀ _ (ne i)
  rw [← e, dist_eq_norm, ← mul_sub, norm_mul, hz, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hj i) hr.le

def fieldSample (z : ι → ℂ) (j : Coord n) : ι → ℂ :=
  fun i => z i * (phases n j i : ℂ)

lemma norm_fieldSample (z : ι → ℂ) (j : Coord n) (i : ι) :
    ‖fieldSample z j i‖ = ‖z i‖ := by
  rw [fieldSample, norm_mul, Circle.norm_coe, mul_one]

lemma tendsto_fieldSample {U : Ultrafilter ι} {z : ι → ℂ} {r : ℂ}
    (hz : Tendsto z U (𝓝 r)) (j : Coord n) :
    Tendsto (fieldSample z j) U (𝓝 (r * (limUnder U (phases n j) : Circle))) :=
  hz.mul ((continuous_subtype_val.tendsto _).comp (phase_tendsto U j))

lemma rotate_mean {U : Filter ι} {z : ι → ℂ} {f : (ι → ℂ) → ℝ} {a : ℝ}
    (h : Mean U (rack n) (fun j => f (fieldSample z j)) a) (k : Coord n) :
    Mean U (rack n) (fun j => f (fieldSample (fieldSample z k) j)) a := by
  obtain ⟨g,hg,h⟩ := h
  let e (i) : Fin (n i) ≃ Fin (n i) := Equiv.addLeft (k i)
  refine ⟨(fun i j => g i (e i j)), fun j => ?_, h.congr fun i => ?_⟩
  · have : fieldSample (fieldSample z k) j = fieldSample z (n := n) (fun i => e i (j i)) := by
      funext i
      simp [fieldSample, phases, e, mul_assoc, sample_add]
    beta_reduce
    rw [this]
    exact hg (fun i => e i (j i))
  · exact congrArg (· / _) ((e i).sum_comp (g i)).symm

/-! ### Spectators -/

omit [Sound] [HasCellAction] in
lemma spin_frame {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (q : ℕ) (M : Fin q → Matrix X Y ℂ) :
    spin q (fun j => M j ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (Equiv.prodAssoc _ _ _).pmat ℂ * ((spin q M ⊗ₖ (1 : Matrix Z Z ℂ)) *
        (Equiv.prodAssoc _ _ _).symm.pmat ℂ) := by
  rw [Equiv.mul_pmat, Equiv.pmat_mul]
  ext ⟨i,x,a⟩ ⟨j,y,b⟩
  rw [spin_apply, submatrix_apply, submatrix_apply, kroneckerMap_apply, spin_apply]
  change (dft q * diagonal (fun k => M k x y * (1 : Matrix Z Z ℂ) a b) * (dft q)ᴴ) i j =
    (dft q * diagonal (fun k => M k x y) * (dft q)ᴴ) i j * (1 : Matrix Z Z ℂ) a b
  by_cases h : a = b <;> simp [one_apply, h]

end

lemma adjoin_spin {B : ThermalReg W.thermalScale} {z : Cell W (modes W n ◇ X)}
    {y : Cell W (modes W n ◇ Y)}
    (M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ) {b : Cell W B}
    (h : Pushes (z ⊠ b) (y ⊠ b) (fun i => spin (n i) (M i) ⊗ₖ 1)) :
    Pushes (adjoin z b) (adjoin y b)
      (fun i => spin (n i) (fun j => M i j ⊗ₖ 1)) := by
  have a := (Cell.pushes_run assocG (z ⊠ b)).inverse
    (U := fun i => (Equiv.prodAssoc _ _ _).symm.pmat ℂ)
    (fun _ => Equiv.pmat_symm_mul _)
  apply ((a.trans h).trans (Cell.pushes_run assocG _)).congr
  exact fun i => (spin_frame _ _).symm

lemma spectator_pack {α : Type*} (T : Term α) (x : α → Cell W X) (b : Cell W Y) :
    T.read x ⊠ b = T.read (fun i => x i ⊠ b) :=
  Term.map_interp (fun z => z ⊠ b) (fun _ _ => LatticeAction.inf_pack ..)
    (fun _ _ => LatticeAction.sup_pack ..) (fun _ _ => LatticeAction.shift_pack ..) T
    (fun _ _ => rfl)

lemma spectator_adjoin {α : Type*} (T : Term α) {A : ThermalReg W.thermalScale}
    (y : α → Cell W (A ◇ X)) (b : Cell W Y) :
    adjoin (T.read y) b = T.read (fun i => adjoin (y i) b) := by
  rw [adjoin, spectator_pack]
  exact Term.map_interp (run assocG) (LatticeAction.run_inf _) (LatticeAction.run_sup _)
    (fun _ _ => LatticeAction.run_shift ..) T (fun _ _ => rfl)

/-- Term rule for Fourier grids with a spectator. -/
lemma Grid.spectator {α : Type*} (T : Term α) (b : Cell W Y)
    {x : Coord n → α → Cell W X} {y : α → Cell W (modes W n ◇ X)}
    (h : ∀ a ∈ T.support, Grid n (fun j => x j a ⊠ b) (adjoin (y a) b)) :
    Grid n (fun j => T.read (x j) ⊠ b) (adjoin (T.read y) b) := by
  simp_rw [spectator_pack, spectator_adjoin]
  exact Grid.read T h

/-! ### Rotating to face a maximum -/

/-- Suppose batches on a radius are obtained in the form
`Y(z)` tabulating the samples `S(z ω^j)`. Then any volume attained
by a batch is attained with the phases recentered to have limit one.
-/
lemma face_volume {S : (ι → ℂ) → Cell W X}
    {Y : (ι → ℂ) → Cell W (modes W n ◇ X)} {r : ℝ} (hr : 0 < r)
    (g : ∀ z, (∀ i, ‖z i‖ = r) → Grid n (fun j => S (fieldSample z j)) (Y z))
    (hc : Cheap W.toPace (rack n))
    (hn : Tendsto n W.U atTop)
    (z₀ : ι → ℂ) (hz₀ : ∀ i, ‖z₀ i‖ = r) :
    ∃ z, (∀ i, ‖z i‖ = r) ∧ Tendsto z W.U (nhds (r : ℂ)) ∧ vol (Y z₀) = vol (Y z) := by
  obtain ⟨k,hk⟩ := recenter hn z₀ hr hz₀
  have e i : ‖fieldSample z₀ k i‖ = r := (norm_fieldSample _ _ i).trans (hz₀ i)
  refine ⟨fieldSample z₀ k, e, hk, ?_⟩
  exact (rotate_mean (f := fun p => vol (S p)) ((g z₀ hz₀).volume hc) k).unique
    ((g _ e).volume hc)

/-- Deficit-with-distance estimate survives batching on a grid.

Here `f` records reference volumes on the circle; `c` their mean.
`b` is a reference level. Use at a favorable phase (volume at least
`b`), while `c` has small excess above `b`. -/
lemma Grid.estimate {x x' : Coord n → Cell W X} {y y' : Cell W (modes W n ◇ X)}
    (h : Grid n x y) (k : Grid n x' y')
    (hc : Cheap W.toPace (rack n)) (hn : Tendsto n W.U atTop)
    {L ε b : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    {f : Circle → ℝ} (hf : Continuous f)
    (fc : (∫ z, f z ∂circleMeasure) ≤ b + ε^2/(16*L))
    (high : b ≤ vol y)
    (bound : ∀ j, dist (x j) (x' j)^2 ≤
      16*L * (f (limUnder W.U (phases n j)) - vol (x j)) + 9*ε^2) :
    dist y y' ≤ 4*ε ∧ vol y ≤ b + ε^2/L := by
  have initial := h.dist_sq_le k hc
    ((((phase_mean hf hn).sub (h.volume hc)).mul (16*L)).add (.const (9*ε^2)))
    bound
  have low := (le_div_iff₀' (show 0 < 16*L by positivity)).mp (sub_le_iff_le_add'.mpr fc)
  constructor
  · refine (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 4*ε)).mp ?_
    have d := mul_le_mul_of_nonneg_left high hL.le
    linear_combination initial + low + 16*d + 6*sq_nonneg ε
  · refine sub_le_iff_le_add'.mp ((le_div_iff₀' hL).mpr ?_)
    linear_combination (initial + low + sq_nonneg (dist y y') + 6*sq_nonneg ε)/16

end Winding
end OAI.NumberTheory.Transcendence.Schanuel
