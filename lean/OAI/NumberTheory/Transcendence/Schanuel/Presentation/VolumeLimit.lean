module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Unitary
import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
## The volume limit

Finiteness and formal properties of volume for finite generators.
The thermal price and direction are held fixed while the hub recedes
continuously along a horizontal ray. Cost is monotone after subtracting
the natural slope; the lower bound comes by transporting the port layout to a
single site and evaluating the resulting matrix price explicitly there.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Spectrum ThermalPrice Filter Topology
open scoped Matrix Kronecker Classical

variable {X Y Z : Type}

def PortLayout.foldBits (m : PortLayout) : ℝ :=
  |(exists_tp_format (m.bank.prod (.atom (wall 0) m.port))).choose|

def PortLayout.foldCost (m : PortLayout) : ℝ := m.foldBits * Real.log 2

lemma PortLayout.foldBits_tp (m : PortLayout) [DecidableEq m.port] :
    TP (m.bank.prod (.atom (wall 0) m.port)) (vec (1 : Matrix m.port m.port ℂ)) m.foldBits :=
  ((exists_tp_format _).choose_spec _).mono (le_abs_self _)

lemma PortLayout.foldCost_nonneg (m : PortLayout) : 0 ≤ m.foldCost :=
  mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))

namespace Gen

variable [Fintype X] [Fintype Y] (g : Gen X) (b : VolumeData) (h : ℝ)

theorem fee_eq [Nonempty X] :
    g.fee b h =
      b.price.log ((Layout.atom (b.hub h) X).prod g.portLayout.bank) (vec g.mat) -
      (h + b.t / 2) * Real.log (Fintype.card X) := by
  rw [fee, face_eq]; rfl

theorem fee_anti : Antitone (g.fee b) := by
  intro k h hle
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_empty, fee_empty]
  have h1 := (abs_le.mp
    (b.price.log_hub (b.hub h) (b.hub k) g.portLayout.bank g.vec_ne)).2
  have ed : dist (b.hub h) (b.hub k) = h - k := by
    rw [VolumeData.hub, VolumeData.hub, Side.dist_hub, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [ed] at h1
  rw [fee_eq, fee_eq]
  linarith

section atom
variable [Nonempty X] [DecidableEq X] (s : LogSVD g.mat) (y : ℝ)
  (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port)
include ha

theorem mass_atom :
    SumAsymptotics.mass (Fintype.card X) (g.fee b h)
      (dist (b.hub h) (wall y) + b.t / 2) (h + b.t / 2)
      = ∑ i, Real.exp ((b.t * s.pitch i) / (dist (b.hub h) (wall y) + b.t / 2)) := by
  have := b.tpos
  rw [fee_mass _ _ _ (by positivity), face_eq, PortLayout.scene, ha]
  exact b.price.stave_pair _ _ s

theorem tends_atom :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.fee b h) atTop (𝓝 (b.t * depth g.mat)) := by
  let W (h : ℝ) := dist (b.hub h) (wall y) + b.t / 2
  let B (h : ℝ) := h + b.t / 2
  have ht : Tendsto (fun h => W h - B h) atTop (𝓝 0) := by
    simpa only [W, B, add_sub_add_right_eq_sub, VolumeData.hub] using b.side.tends_hub_wall y
  have hb : Tendsto B atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hw : Tendsto W atTop atTop := by
    simpa using ht.add_atTop hb
  let s := LogSVD.choose _ g.surj
  have t := SumAsymptotics.tends (d := fun _ : X => 1) (D := Fintype.card X) (g := g.fee b)
    (x := fun i => b.t * s.pitch i)
    (fun _ => zero_le_one) (by simp) (fun _ => tendsto_const_nhds) ht hw
    (.of_forall (fun h => by
      unfold W B
      rw [g.mass_atom b h s y ha]
      simp [SumAsymptotics.mass]))
  rw [s.depth_eq, Finset.mul_sum]
  simpa only [one_mul, zero_mul, add_zero] using t

end atom

/-- Same matrix, with port layout collapsed to the origin. -/
@[expose, implicit_reducible] def folded : Gen X where
  portLayout := .atom 0 g.portLayout.port
  mat := g.mat
  surj := g.surj

theorem fee_folded :
    |g.fee b h - g.folded.fee b h| ≤ g.portLayout.foldCost := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa only [fee_empty, sub_self, abs_zero] using g.portLayout.foldCost_nonneg
  rw [fee_eq, fee_eq, sub_sub_sub_cancel_right,
    show g.folded.portLayout.bank = Layout.atom (wall 0) g.portLayout.port from PortLayout.atom_bank ..]
  exact b.price.log_shift_right g.portLayout.foldBits_tp _ g.vec_ne

theorem depth_le_fee [DecidableEq X] :
    b.t * depth g.mat / Fintype.card X - g.portLayout.foldCost ≤ g.fee b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa [fee_empty] using g.portLayout.foldCost_nonneg
  have hlim : Tendsto (fun k => (Fintype.card X : ℝ) * g.folded.fee b k)
      atTop (𝓝 (b.t * depth g.mat)) :=
    g.folded.tends_atom b 0 (PortLayout.atom_bank ..)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), mul_comm _ (Fintype.card X : ℝ)]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop h] with k hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [g.fee_anti b hk, (abs_le.mp (g.fee_folded b k)).1]

theorem fee_le_depth [DecidableEq X] (s : LogSVD g.mat)
    {M : ℝ} (hx : ∀ i, |b.t * s.pitch i| ≤ M)
    (hh : 0 ≤ h) (hm : M ≤ h + b.t / 2) :
    g.fee b h ≤ b.t * depth g.mat / Fintype.card X +
      M ^ 2 / (h + b.t / 2) + g.portLayout.foldCost := by
  have := b.tpos
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_empty, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    have := g.portLayout.foldCost_nonneg
    positivity
  have hp := g.folded.mass_atom b h s 0 (PortLayout.atom_bank ..)
  have ed : dist (b.hub h) (wall 0) = h := by
    rw [VolumeData.hub, Side.dist_hub_wall, zero_pow (by decide), add_zero,
      Real.sqrt_sq hh]
  rw [ed] at hp
  rw [s.depth_eq, Finset.mul_sum]
  have h1 := (SumAsymptotics.equal (by positivity) hx hm hp).2
  linarith [(abs_le.mp (g.fee_folded b h)).2]

theorem fee_bdd : BddBelow (Set.range (g.fee b)) :=
  ⟨_, Set.forall_mem_range.mpr (fun h => g.depth_le_fee b h)⟩

theorem vol_le : g.vol b ≤ g.fee b h := ciInf_le (g.fee_bdd b) h

theorem tends_fee : Tendsto (g.fee b) atTop (𝓝 (g.vol b)) :=
  tendsto_atTop_ciInf (g.fee_anti b) (g.fee_bdd b)

theorem tends_total :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.fee b h) atTop (𝓝 (g.total b)) :=
  tendsto_const_nhds.mul (g.tends_fee b)

theorem total_atom [DecidableEq X] (y : ℝ)
    (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port) :
    g.total b = b.t * depth g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(LogSVD.choose _ g.surj).depth_eq]; simp [total_empty]
  · exact tendsto_nhds_unique (g.tends_total b) (g.tends_atom b y ha)

theorem vol_eq : g.vol b = g.total b / Fintype.card X := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [vol_empty]
  · rw [total, mul_div_cancel_left₀ _ (by positivity)]

theorem total_wire [Nonempty X] (y : ℝ) : (wire y X).total b = 0 := by
  rw [total_atom _ _ y (PortLayout.atom_bank ..), wire_mat,
    depth_of_iso _ (by simp), mul_zero]

theorem vol_wire [Nonempty X] (y : ℝ) : (wire y X).vol b = 0 := by
  rw [vol_eq, total_wire, zero_div]

theorem vol_near_depth [DecidableEq X] :
    |g.vol b - b.t * depth g.mat / Fintype.card X| ≤ g.portLayout.foldCost := by
  have e : g.folded.vol b = b.t * depth g.mat / Fintype.card X := by
    rw [g.folded.vol_eq, g.folded.total_atom b 0 (PortLayout.atom_bank ..)]
    rfl
  rw [← e]
  exact le_of_tendsto ((g.tends_fee b).sub (g.folded.tends_fee b)).abs
    (.of_forall (g.fee_folded b))

theorem face_reindex (e : Y ≃ X) :
    (g.rows e e.injective).face b h = g.face b h := by
  rcases isEmpty_or_nonempty Y with he | hn
  · have : IsEmpty X := ⟨fun x => isEmptyElim (e.symm x)⟩
    rw [face_empty, face_empty]
  have := hn.map e
  rw [face_eq, face_eq]
  refine b.price.equiv (e := e.prodCongr (Equiv.refl _)) ?_ (vec g.mat)
  rintro _ _ _ ⟨h,k⟩; exact ⟨fun r => congrArg e (h r),k⟩

theorem fee_reindex (e : Y ≃ X) :
    (g.rows e e.injective).fee b h = g.fee b h := by
  rw [fee, fee, face_reindex, Fintype.card_congr e]

theorem vol_reindex (e : Y ≃ X) :
    (g.rows e e.injective).vol b = g.vol b := by
  simp only [vol, fee_reindex]

theorem total_reindex (e : Y ≃ X) :
    (g.rows e e.injective).total b = g.total b := by
  rw [total, total, vol_reindex, Fintype.card_congr e]

theorem face_prod (g : Gen X) (g' : Gen Y) (b : VolumeData) (h : ℝ) :
    (g.prod g').face b h = g.face b h * g'.face b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_empty]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [face_empty]
  rw [face_eq, face_eq, face_eq, ← b.price.mul, PortLayout.scene,
    show (g.prod g').portLayout.bank = g.portLayout.bank.prod g'.portLayout.bank from PortLayout.prod_bank ..]
  refine b.price.equiv (e := Equiv.prodProdProdComm ..) ?_ (tmul (vec g.mat) (vec g'.mat))
  rintro _ _ _ ⟨h,⟨h1,h2⟩⟩
  exact ⟨⟨fun r => (congrArg (Prod.fst : X × Y → X) (h r)), h1⟩,
    ⟨fun r => (congrArg (Prod.snd : X × Y → Y) (h r)), h2⟩⟩

theorem fee_prod [Nonempty X] [Nonempty Y]
    (g : Gen X) (g' : Gen Y) (b : VolumeData) (h : ℝ) :
    (g.prod g').fee b h = g.fee b h + g'.fee b h := by
  rw [fee, fee, fee, face_prod, Real.log_mul (face_pos ..).ne' (face_pos ..).ne',
    Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

theorem vol_prod [Nonempty X] [Nonempty Y] (g : Gen X) (g' : Gen Y) (b : VolumeData) :
    (g.prod g').vol b = g.vol b + g'.vol b := by
  apply tendsto_nhds_unique ((g.prod g').tends_fee b)
  simpa only [Function.comp_def, funext (fee_prod g g' b)] using
    (g.tends_fee b).add (g'.tends_fee b)

theorem total_prod (g : Gen X) (g' : Gen Y) (b : VolumeData) :
    (g.prod g').total b =
      Fintype.card Y * g.total b + Fintype.card X * g'.total b := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_empty]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [total_empty]
  rw [total, total, total, vol_prod, Fintype.card_prod, Nat.cast_mul]
  ring

theorem face_le {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a) (hop : Op M c) :
    g.face b h ≤ 2 ^ a * c ^ b.t * g'.face b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_empty]
  rw [face_eq, face_eq, eq]
  exact b.price.kernel_right ht hop _ _

theorem fee_le [Nonempty X]
    {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : Op M (Real.exp c)) :
    g.fee b h ≤ g'.fee b h + (a * Real.log 2 + b.t * c) := by
  rw [fee_eq, fee_eq, eq, sub_add_eq_add_sub]
  apply sub_le_sub_right
  exact b.price.log_kernel_right ht hop _ (by rw [← eq]; exact g.vec_ne)

theorem total_le {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : Op M (Real.exp c)) :
    g.total b ≤ g'.total b + Fintype.card X * (a * Real.log 2 + b.t * c) := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_empty]
  rw [total, total, ← mul_add]
  exact mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto'
    (g.tends_fee b) ((g'.tends_fee b).add_const _) (fun h => fee_le b h eq ht hop)) (by positivity)

section Shift
variable [Nonempty X]

@[expose] def offset (g : Gen X) (b : VolumeData) (h y : ℝ) : ℝ :=
  b.price.log (g.portLayout.scene (loc (b.side.sign * h) y) X) (vec g.mat) -
    (h + b.t / 2) * Real.log (Fintype.card X)

theorem vol_le_offset (y : ℝ) :
    g.vol b ≤ g.offset b h y := by
  let q := loc (b.side.sign * h) y
  have ht : Tendsto (fun k => g.offset b h y +
      (dist (b.hub k) q - (k-h)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.offset b h y)) := by
    simpa only [zero_mul, add_zero, VolumeData.hub, q] using
      (b.side.tends_hub_loc h y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.offset b h y)
  apply le_of_tendsto_of_tendsto' (g.tends_fee b) ht
  intro k
  have hle := (abs_le.mp (b.price.log_hub (b.hub k) q g.portLayout.bank g.vec_ne)).2
  rw [fee_eq, offset, PortLayout.scene]
  unfold q at *
  linarith

theorem tends_offset (y : ℝ) :
    Tendsto (fun h => g.offset b h y) atTop (𝓝 (g.vol b)) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun h =>
    ha.trans_le (g.vol_le_offset b h y), ?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := ((g.tends_fee b).eventually (gt_mem_nhds ha)).exists
  change g.fee b k < a at hk
  have ht : Tendsto (fun h => g.fee b k +
      (dist (loc (b.side.sign * h) y) (b.hub k) - (h-k)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.fee b k)) := by
    have e (h : ℝ) : dist (loc (b.side.sign * h) y) (b.hub k) =
        dist (b.side.hub h) (loc (b.side.sign * k) y) := by
      rw [dist_comm, VolumeData.hub, Side.dist_hub_loc, Side.dist_hub_loc, sub_sq_comm]
    simpa only [e, zero_mul, add_zero] using
      (b.side.tends_hub_loc k y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.fee b k)
  filter_upwards [ht.eventually (gt_mem_nhds hk)] with h hh
  apply lt_of_le_of_lt _ (show _ < a from hh)
  rw [offset, fee_eq, PortLayout.scene]
  have := (abs_le.mp (b.price.log_hub (loc (b.side.sign * h) y)
    (b.hub k) g.portLayout.bank g.vec_ne)).2
  linarith

end Shift
end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
