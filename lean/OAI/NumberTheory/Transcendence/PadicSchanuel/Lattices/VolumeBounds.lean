module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.TensorNormBounds
import OAI.NumberTheory.Transcendence.Tensor.Price.Width
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
-- Reusing opaque Archimedean fold constants (their definitions are place-independent).
import all OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Finiteness and estimates for generator volumes

With the thermal price and direction fixed, the evaluation point recedes
along a horizontal ray. Subtracting the natural slope makes its cost
monotone. For a lower bound, move the port layout to a single site and
evaluate the matrix price there.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Spectrum ThermalPrice Filter Topology
open scoped Matrix Kronecker Classical

variable {X Y Z : Type}

namespace Gen

variable [Fintype X] [Fintype Y] (g : Gen X) (b : ValuedVolumeData) (h : ℝ)

theorem fee_eqₚ [Nonempty X] :
    g.feeₚ b h =
      b.price.log ((Layout.atom (b.hub h) X).prod g.portLayout.bank) (vec g.mat) -
      h * Real.log (Fintype.card X) := by
  rw [feeₚ, face_eqₚ]; rfl

theorem fee_antiₚ : Antitone (g.feeₚ b) := by
  intro k h hle
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_emptyₚ, fee_emptyₚ]
  have h1 := (abs_le.mp
    (b.price.log_hub (b.hub h) (b.hub k) g.portLayout.bank g.vec_ne)).2
  have ed : dist (b.hub h) (b.hub k) = h - k := by
    rw [ValuedVolumeData.hub, ValuedVolumeData.hub, Side.dist_hub, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [ed] at h1
  rw [fee_eqₚ, fee_eqₚ]
  linarith

section atom
variable [Nonempty X] [DecidableEq X] (s : ValuedSVD g.mat) (y : ℝ)
  (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port)
include ha

theorem mass_atomₚ (hh : 0 < h) :
    SumAsymptotics.mass (Fintype.card X) (g.feeₚ b h)
      (dist (b.hub h) (wall y)) h
      = ∑ i, Real.exp ((b.t * s.pitch i) / (dist (b.hub h) (wall y))) := by
  have hd : 0 < dist (b.hub h) (wall y) := by
    rw [ValuedVolumeData.hub, Side.dist_hub_wall]; positivity
  rw [fee_massₚ _ _ _ hd, face_eqₚ, PortLayout.scene, ha]
  exact b.price.stave_pair hd s

theorem tends_atomₚ :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.feeₚ b h) atTop (𝓝 (b.t * depthₚ g.mat)) := by
  let W (h : ℝ) := dist (b.hub h) (wall y)
  let B (h : ℝ) := h
  have ht : Tendsto (fun h => W h - B h) atTop (𝓝 0) := by
    exact b.side.tends_hub_wall y
  have hb : Tendsto B atTop atTop := tendsto_id
  have hw : Tendsto W atTop atTop := by
    simpa using ht.add_atTop hb
  let s := ValuedSVD.choose _ g.surj
  have t := SumAsymptotics.tends (d := fun _ : X => 1) (D := Fintype.card X) (g := g.feeₚ b)
    (x := fun i => b.t * s.pitch i)
    (fun _ => zero_le_one) (by simp) (fun _ => tendsto_const_nhds) ht hw
    ((eventually_gt_atTop 0).mono (fun h hh => by
      unfold W B
      rw [g.mass_atomₚ b h s y ha hh]
      simp [SumAsymptotics.mass]))
  rw [s.depth_eq, Finset.mul_sum]
  simpa only [one_mul, zero_mul, add_zero] using t

end atom

theorem fee_foldedₚ :
    |g.feeₚ b h - g.folded.feeₚ b h| ≤ g.portLayout.foldCost := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa only [fee_emptyₚ, sub_self, abs_zero] using g.portLayout.foldCost_nonneg
  rw [fee_eqₚ, fee_eqₚ, sub_sub_sub_cancel_right,
    show g.folded.portLayout.bank = Layout.atom (wall 0) g.portLayout.port from PortLayout.atom_bank ..]
  exact b.price.log_shift_right g.portLayout.foldBits_tp _ g.vec_ne

theorem depth_le_feeₚ [DecidableEq X] :
    b.t * depthₚ g.mat / Fintype.card X - g.portLayout.foldCost ≤ g.feeₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa [fee_emptyₚ] using g.portLayout.foldCost_nonneg
  have hlim : Tendsto (fun k => (Fintype.card X : ℝ) * g.folded.feeₚ b k)
      atTop (𝓝 (b.t * depthₚ g.mat)) :=
    g.folded.tends_atomₚ b 0 (PortLayout.atom_bank ..)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), mul_comm _ (Fintype.card X : ℝ)]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop h] with k hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [g.fee_antiₚ b hk, (abs_le.mp (g.fee_foldedₚ b k)).1]

theorem fee_le_depthₚ [DecidableEq X] (s : ValuedSVD g.mat)
    {M : ℝ} (hx : ∀ i, |b.t * s.pitch i| ≤ M)
    (hh : 0 < h) (hm : M ≤ h) :
    g.feeₚ b h ≤ b.t * depthₚ g.mat / Fintype.card X +
      M ^ 2 / h + g.portLayout.foldCost := by
  have := b.tpos
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_emptyₚ, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    have := g.portLayout.foldCost_nonneg
    positivity
  have hp := g.folded.mass_atomₚ b h s 0 (PortLayout.atom_bank ..) hh
  have ed : dist (b.hub h) (wall 0) = h := by
    rw [ValuedVolumeData.hub, Side.dist_hub_wall, zero_pow (by decide), add_zero,
      Real.sqrt_sq hh.le]
  rw [ed] at hp
  rw [s.depth_eq, Finset.mul_sum]
  have h1 := (SumAsymptotics.equal (by positivity) hx hm hp).2
  linarith [(abs_le.mp (g.fee_foldedₚ b h)).2]

theorem fee_bddₚ : BddBelow (Set.range (g.feeₚ b)) :=
  ⟨_, Set.forall_mem_range.mpr (fun h => g.depth_le_feeₚ b h)⟩

theorem vol_leₚ : g.volₚ b ≤ g.feeₚ b h := ciInf_le (g.fee_bddₚ b) h

theorem tends_feeₚ : Tendsto (g.feeₚ b) atTop (𝓝 (g.volₚ b)) :=
  tendsto_atTop_ciInf (g.fee_antiₚ b) (g.fee_bddₚ b)

theorem tends_totalₚ :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.feeₚ b h) atTop (𝓝 (g.totalₚ b)) :=
  tendsto_const_nhds.mul (g.tends_feeₚ b)

theorem total_atomₚ [DecidableEq X] (y : ℝ)
    (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port) :
    g.totalₚ b = b.t * depthₚ g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(ValuedSVD.choose _ g.surj).depth_eq]; simp [total_emptyₚ]
  · exact tendsto_nhds_unique (g.tends_totalₚ b) (g.tends_atomₚ b y ha)

theorem vol_eqₚ : g.volₚ b = g.totalₚ b / Fintype.card X := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [vol_emptyₚ]
  · rw [totalₚ, mul_div_cancel_left₀ _ (by positivity)]

theorem total_wireₚ [Nonempty X] (y : ℝ) : (wire y X).totalₚ b = 0 := by
  rw [total_atomₚ _ _ y (PortLayout.atom_bank ..), wire_mat,
    depth_of_isoₚ _ .one, mul_zero]

theorem vol_wireₚ [Nonempty X] (y : ℝ) : (wire y X).volₚ b = 0 := by
  rw [vol_eqₚ, total_wireₚ, zero_div]

theorem vol_near_depthₚ [DecidableEq X] :
    |g.volₚ b - b.t * depthₚ g.mat / Fintype.card X| ≤ g.portLayout.foldCost := by
  have e : g.folded.volₚ b = b.t * depthₚ g.mat / Fintype.card X := by
    rw [g.folded.vol_eqₚ, g.folded.total_atomₚ b 0 (PortLayout.atom_bank ..)]
    rfl
  rw [← e]
  exact le_of_tendsto ((g.tends_feeₚ b).sub (g.folded.tends_feeₚ b)).abs
    (.of_forall (g.fee_foldedₚ b))

theorem face_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).faceₚ b h = g.faceₚ b h := by
  rcases isEmpty_or_nonempty Y with he | hn
  · have : IsEmpty X := ⟨fun x => isEmptyElim (e.symm x)⟩
    rw [face_emptyₚ, face_emptyₚ]
  have := hn.map e
  rw [face_eqₚ, face_eqₚ]
  refine b.price.equiv (e := e.prodCongr (Equiv.refl _)) ?_ (vec g.mat)
  rintro _ _ _ ⟨h,k⟩; exact ⟨fun r => congrArg e (h r),k⟩

theorem fee_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).feeₚ b h = g.feeₚ b h := by
  rw [feeₚ, feeₚ, face_reindexₚ, Fintype.card_congr e]

theorem vol_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).volₚ b = g.volₚ b := by
  simp only [volₚ, fee_reindexₚ]

theorem total_reindexₚ (e : Y ≃ X) :
    (g.rows e e.injective).totalₚ b = g.totalₚ b := by
  rw [totalₚ, totalₚ, vol_reindexₚ, Fintype.card_congr e]

theorem face_prodₚ (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) (h : ℝ) :
    (g.prod g').faceₚ b h = g.faceₚ b h * g'.faceₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_emptyₚ]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [face_emptyₚ]
  rw [face_eqₚ, face_eqₚ, face_eqₚ, ← b.price.mul, PortLayout.scene,
    show (g.prod g').portLayout.bank = g.portLayout.bank.prod g'.portLayout.bank from PortLayout.prod_bank ..]
  refine b.price.equiv (e := Equiv.prodProdProdComm ..) ?_ (tmul (vec g.mat) (vec g'.mat))
  rintro _ _ _ ⟨h,⟨h1,h2⟩⟩
  exact ⟨⟨fun r => (congrArg (Prod.fst : X × Y → X) (h r)), h1⟩,
    ⟨fun r => (congrArg (Prod.snd : X × Y → Y) (h r)), h2⟩⟩

theorem fee_prodₚ [Nonempty X] [Nonempty Y]
    (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) (h : ℝ) :
    (g.prod g').feeₚ b h = g.feeₚ b h + g'.feeₚ b h := by
  rw [feeₚ, feeₚ, feeₚ, face_prodₚ, Real.log_mul (face_posₚ ..).ne' (face_posₚ ..).ne',
    Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

theorem vol_prodₚ [Nonempty X] [Nonempty Y] (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) :
    (g.prod g').volₚ b = g.volₚ b + g'.volₚ b := by
  apply tendsto_nhds_unique ((g.prod g').tends_feeₚ b)
  simpa only [Function.comp_def, funext (fee_prodₚ g g' b)] using
    (g.tends_feeₚ b).add (g'.tends_feeₚ b)

theorem total_prodₚ (g : Gen X) (g' : Gen Y) (b : ValuedVolumeData) :
    (g.prod g').totalₚ b =
      Fintype.card Y * g.totalₚ b + Fintype.card X * g'.totalₚ b := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_emptyₚ]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [total_emptyₚ]
  rw [totalₚ, totalₚ, totalₚ, vol_prodₚ, Fintype.card_prod, Nat.cast_mul]
  ring

theorem face_leₚ {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a) (hop : EntrywiseNormBound M c) :
    g.faceₚ b h ≤ 2 ^ a * c ^ b.t * g'.faceₚ b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_emptyₚ]
  rw [face_eqₚ, face_eqₚ, eq]
  exact b.price.kernel_right ht hop _ _

theorem fee_leₚ [Nonempty X]
    {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp c)) :
    g.feeₚ b h ≤ g'.feeₚ b h + (a * Real.log 2 + b.t * c) := by
  rw [fee_eqₚ, fee_eqₚ, eq, sub_add_eq_add_sub]
  apply sub_le_sub_right
  exact b.price.log_kernel_right ht hop _ (by rw [← eq]; exact g.vec_ne)

theorem total_leₚ {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : EntrywiseNormBound M (Real.exp c)) :
    g.totalₚ b ≤ g'.totalₚ b + Fintype.card X * (a * Real.log 2 + b.t * c) := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_emptyₚ]
  rw [totalₚ, totalₚ, ← mul_add]
  exact mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto'
    (g.tends_feeₚ b) ((g'.tends_feeₚ b).add_const _) (fun h => fee_leₚ b h eq ht hop)) (by positivity)

section Shift
variable [Nonempty X]

@[expose] def offsetₚ (g : Gen X) (b : ValuedVolumeData) (h y : ℝ) : ℝ :=
  b.price.log (g.portLayout.scene (loc (b.side.sign * h) y) X) (vec g.mat) -
    h * Real.log (Fintype.card X)

theorem vol_le_offsetₚ (y : ℝ) :
    g.volₚ b ≤ g.offsetₚ b h y := by
  let q := loc (b.side.sign * h) y
  have ht : Tendsto (fun k => g.offsetₚ b h y +
      (dist (b.hub k) q - (k-h)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.offsetₚ b h y)) := by
    simpa only [zero_mul, add_zero, ValuedVolumeData.hub, q] using
      (b.side.tends_hub_loc h y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.offsetₚ b h y)
  apply le_of_tendsto_of_tendsto' (g.tends_feeₚ b) ht
  intro k
  have hle := (abs_le.mp (b.price.log_hub (b.hub k) q g.portLayout.bank g.vec_ne)).2
  rw [fee_eqₚ, offsetₚ, PortLayout.scene]
  unfold q at *
  linarith

theorem tends_offsetₚ (y : ℝ) :
    Tendsto (fun h => g.offsetₚ b h y) atTop (𝓝 (g.volₚ b)) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun h =>
    ha.trans_le (g.vol_le_offsetₚ b h y), ?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := ((g.tends_feeₚ b).eventually (gt_mem_nhds ha)).exists
  change g.feeₚ b k < a at hk
  have ht : Tendsto (fun h => g.feeₚ b k +
      (dist (loc (b.side.sign * h) y) (b.hub k) - (h-k)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.feeₚ b k)) := by
    have e (h : ℝ) : dist (loc (b.side.sign * h) y) (b.hub k) =
        dist (b.side.hub h) (loc (b.side.sign * k) y) := by
      rw [dist_comm, ValuedVolumeData.hub, Side.dist_hub_loc, Side.dist_hub_loc, sub_sq_comm]
    simpa only [e, zero_mul, add_zero] using
      (b.side.tends_hub_loc k y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.feeₚ b k)
  filter_upwards [ht.eventually (gt_mem_nhds hk)] with h hh
  apply lt_of_le_of_lt _ (show _ < a from hh)
  rw [offsetₚ, fee_eqₚ, PortLayout.scene]
  have := (abs_le.mp (b.price.log_hub (loc (b.side.sign * h) y)
    (b.hub k) g.portLayout.bank g.vec_ne)).2
  linarith

end Shift
end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
