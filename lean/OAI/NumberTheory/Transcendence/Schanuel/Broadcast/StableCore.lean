module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Replicas
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Transmission
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Readout
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Subfamily

/-!
# The classical core

With replica actions and readings, we construct a `StateSpace` with a `Transmission`.
Compatibility requirements wrapped in `Broadcast.Design`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Broadcast

open Circuit CAT Raw Filter Topology

variable {B : Broadcast} {X Y Z W : Type}

namespace ReplicaSwap

variable (D : B.ReplicaSwap)

/-! ## The healthy stable core -/

def Good (x : B.Raw X) := Healthy x ∧ D.Stable x

theorem good_axis (X : Type) [Alphabet X] (t : ℝ) : D.Good (axis B X t) :=
  ⟨healthy_axis .., D.stable_axis ..⟩

theorem good_pack (x : B.Raw X) (y : B.Raw Y) : D.Good (x ⊠ y) ↔ D.Good x ∧ D.Good y := by
  rw [Good, healthy_pack, stable_pack]
  exact and_and_and_comm

def core : Subfamily B.Raw where
  carrier _ := {x | D.Good x}
  pack_mem hx hy := (D.good_pack ..).mpr ⟨hx, hy⟩
  run_mem e x h := ⟨(healthy_run e x).mpr h.1, h.2.act e⟩
  vac_mem :=
    (show vac (X := B.Raw) = axis B Unit 0 from Subsingleton.elim ..).symm ▸ D.good_axis Unit 0

instance : D.core.Round where
  closed _ := closed_healthy.inter D.stable_closed
  geo _ := geo_healthy.inter D.stable_geo
  wet _ u h := ⟨wet_healthy u (fun z => (h z).1), D.stable_wet u (fun z => (h z).2)⟩

def root (X : Type) [Alphabet X] (t : ℝ) : D.core.obj X :=
  ⟨axis B X t, D.good_axis X t⟩

theorem rooted [Alphabet X] (l : Line (D.core.obj X))
    (h : ∀ t, l t = D.root X t) (x : D.core.obj X) : x ∈ l.parallel := by
  have hl : l.map Subfamily.isometry_val = axis B X :=
    Line.ext fun t => congrArg (fun y => y.1) (h t)
  rw [← l.map_mem_parallel Subfamily.isometry_val, hl]
  exact x.2.1

def rotate (n : ℕ) (x : D.core.obj (X × Y)) : D.core.obj (X × Y) :=
  ⟨(D.turn n).press x.1, ((D.turn n).healthy_press _).mpr x.2.1, x.2.2.turn n⟩

theorem isometry_rotate (n : ℕ) : Isometry (D.rotate (X := X) (Y := Y) n) :=
  Isometry.of_dist_eq fun x y => (D.turn n).isometry_press.dist_eq x.1 y.1

theorem wet_rotate (n : ℕ) : WMap (D.rotate (X := X) (Y := Y) n) :=
  ⟨(D.isometry_rotate n).continuous, fun u v h =>
    Subtype.ext ((D.turn n).wet_press.map (Subfamily.loopMap u) (Subfamily.loopMap v)
      (fun z => congrArg (fun y => y.1) (h z)))⟩

theorem detect (x : D.core.obj (X × Y)) :
    Tendsto (fun n => D.rotate n x) atTop (𝓝 x) ↔
      ∃ a : D.core.obj X, ∃ b : D.core.obj Y, x = a ⊠ b := by
  rw [Subfamily.isometry_val.isEmbedding.tendsto_nhds_iff]
  refine x.2.2.detect.trans ?_
  constructor
  · rintro ⟨a, b, h⟩
    have hg : D.Good (a ⊠ b) := h ▸ x.2
    obtain ⟨ha, hb⟩ := (D.good_pack ..).mp hg
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext h⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.1, b.1, rfl⟩

end ReplicaSwap

variable {ι : Type} {w : Presentation.ThermalScale ι}

/-- Ingredients of a state space with transmission. -/
structure Design (E : ThermalSystem w) (P : Pattern w) (B : Broadcast) where
  fold : B.ReplicaSwap
  link : Link E P B
  readout : Readout E P
  /-- Replica acts trivially on paired readings. -/
  fixed {X Y : Type} [Alphabet X] (f : X → Y) (n : ℕ)
      {b t : ℝ} (hb : b ≤ 0) (ht : 0 ≤ t) :
    (fold.fan n).push (link.early.symm (readout.read (Prod.map f f) b 0 t)) =
      link.early.symm (readout.read (Prod.map f f) b 0 t)
  /-- Turn is by a localized block gate. -/
  gate (X : Type) [Alphabet X] (n : ℕ) :
    ∃ g : P.block X ⇝ P.block X,
      ∀ (Y : Type) [Alphabet Y] (x : B (X × Y)),
        link.act (invG (P.zip X Y) ⨟ g ⨷ idG ⨟ P.zip X Y) x = (fold.turn n).push x

namespace Design

variable {E : ThermalSystem w} {P : Pattern w} (D : Design E P B)

/-! ## Readings in raw wires -/

section
variable [Alphabet X] {t : ℝ}

def arc (f : X → Y) (t : ℝ) (n : ℕ) : B X :=
  D.link.early.symm (D.readout.read f (-n) 0 t)

theorem arc_law {f : X → Y} {g : X → Z} (h : Refines f g) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (n : ℕ) :
    dist (D.arc f s n) (D.arc g t n) ^ 2 =
      (s - t) ^ 2 * shannon g + s ^ 2 * (shannon f - shannon g) := by
  have h₀ : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  rw [← D.link.dist_early_sq, arc, arc, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    D.readout.dist_read_read_sq h h₀ hs h₀ ht]
  ring

theorem arc_zero (f : X → Y) (n : ℕ) : D.arc f 0 n = B.ghz X (-n) 0 := by
  have h₀ : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  rw [arc, D.readout.read_diag f h₀, ← D.link.early_ghz X h₀, Equiv.symm_apply_apply]

theorem exists_point (f : X → Y) (t : ℝ) :
    ∃ x, 0 ≤ t → Lim (D.arc f t) x := by
  by_cases ht : 0 ≤ t
  · suffices ∃ x, Lim (D.arc f t) x by exact ⟨this.choose, fun _ => this.choose_spec⟩
    refine Raw.exists_lim ⟨√(t ^ 2 * shannon f),
      Eventually.of_forall fun n => Real.le_sqrt_of_sq_le ?_⟩
    dsimp only
    rw [← D.arc_zero f, D.arc_law (.refl f) ht le_rfl]
    exact le_of_eq (by ring)
  · exact ⟨axis B X 0, fun h => (ht h).elim⟩

def point (f : X → Y) (t : ℝ) : B.Raw X := (D.exists_point f t).choose

theorem lim_point (f : X → Y) (ht : 0 ≤ t) : Lim (D.arc f t) (D.point f t) :=
  (D.exists_point f t).choose_spec ht

theorem point_law {f : X → Y} {g : X → Z} (h : Refines f g) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    dist (D.point f s) (D.point g t) ^ 2 =
      (s - t) ^ 2 * shannon g + s ^ 2 * (shannon f - shannon g) :=
  tendsto_nhds_unique (((D.lim_point f hs).dist (D.lim_point g ht)).pow 2)
    (tendsto_const_nhds.congr fun n => (D.arc_law h hs ht n).symm)

theorem point_zero (f : X → Y) : D.point f 0 = axis B X 0 :=
  (D.lim_point f le_rfl).eq (lim_axis ..) (D.arc_zero f)

theorem point_pair [Alphabet Z] (f : X → Y) (g : Z → W) (ht : 0 ≤ t) :
    D.point (Prod.map f g) t = D.point f t ⊠ D.point g t := by
  refine (D.lim_point _ ht).eq ((D.lim_point _ ht).pack (D.lim_point _ ht)) fun n => ?_
  apply D.link.early.injective
  simp only [Link.early_pack, arc, Equiv.apply_symm_apply]
  exact D.readout.read_pair _ _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht

theorem run_point [Alphabet Y] (e : X ≃ Y) (f : X → Z) (ht : 0 ≤ t) :
    run e (D.point f t) = D.point (f ∘ e.symm) t := by
  refine ((D.lim_point _ ht).run e).eq (D.lim_point _ ht) fun n => ?_
  apply D.link.early.injective
  simp only [Link.early_run, arc, Equiv.apply_symm_apply]
  exact D.readout.run_read _ _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht

theorem dist_point_axis (f : X → Y) (ht : 0 ≤ t) (s : ℝ) :
    dist (D.point f t) (axis B X s) ^ 2 =
      (t - s) ^ 2 * shannon f + (0 - s) ^ 2 * (width X - shannon f) := by
  refine tendsto_nhds_unique (((D.lim_point _ ht).dist (lim_axis ..)).pow 2)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_bottom s] with n hs
  rw [← D.link.dist_early_sq, D.link.early_ghz X hs, arc, Equiv.apply_symm_apply]
  exact (D.readout.dist_read_ghz_sq _ (neg_nonpos.mpr (Nat.cast_nonneg n)) ht hs).symm

theorem point_id (ht : 0 ≤ t) : D.point (@id X) t = axis B X t := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, D.dist_point_axis _ ht, shannon_id]
  ring

open scoped NNReal in
theorem healthy_point (f : X → Y) (ht : 0 ≤ t) : Healthy (D.point f t) := by
  refine tendsto_nhds_unique
    (((axis B X).pos.tendsto_sq (D.point f t)).add ((axis B X).neg.tendsto_sq (D.point f t))) ?_
  have hs : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.map_coe_atTop.le
  refine (tendsto_const_nhds (x := t ^ 2 * shannon f) |>.div_atTop hs).congr fun s => ?_
  rw [Line.pos_apply, Line.neg_apply, D.dist_point_axis _ ht, D.dist_point_axis _ ht,
    Line.pos_speed, Line.neg_speed, axis_speed, mul_pow, Real.sq_sqrt (width_nonneg _)]
  ring

theorem stable_point (f : X → Y) (ht : 0 ≤ t) : D.fold.Stable (D.point f t) := by
  rw [ReplicaSwap.Stable, ← D.point_pair f f ht]
  refine tendsto_const_nhds.congr fun n => Eq.symm ?_
  have h := D.lim_point (Prod.map f f) ht
  exact (h.press _).eq h (fun m => D.fixed f n (neg_nonpos.mpr (Nat.cast_nonneg m)) ht)

/-! ## Assembly -/

def reading (f : X → Y) (t : ℝ) : D.fold.core.obj X :=
  ⟨D.point f (max 0 t), D.healthy_point f (le_max_left ..), D.stable_point f (le_max_left ..)⟩

theorem val_reading (f : X → Y) (ht : 0 ≤ t) : (D.reading f t).1 = D.point f t := by
  change D.point f (max 0 t) = _
  rw [max_eq_right ht]

end

def arena : StateSpace where
  S := D.fold.core.obj
  alphabet x := x.1.alphabet
  anchor := D.fold.root
  dist_anchor_sq X _ s t := by
    change dist (axis B X s) (axis B X t) ^ 2 = _
    rw [Line.dist_eq, axis_speed, mul_pow, Real.sq_sqrt (width_nonneg _), Real.dist_eq, sq_abs]
  anchor_prod X Y _ _ t := Subtype.ext (congrArg (fun l : Line _ => l t) (axis_prod B X Y))
  run_anchor e t := Subtype.ext (run_axis B e t)
  healthy := D.fold.rooted
  read := D.reading
  dist_read_sq f _ _ hs ht := by
    rw [← Subfamily.isometry_val.dist_eq, D.val_reading _ hs, D.val_reading _ ht,
      D.point_law (.refl f) hs ht]
    ring
  read_zero f := Subtype.ext ((D.val_reading f le_rfl).trans (D.point_zero f))
  read_id _ _ _ ht := Subtype.ext ((D.val_reading _ ht).trans (D.point_id ht))
  read_pair f g _ ht := Subtype.ext (by
    rw [Subfamily.val_pack, D.val_reading _ ht, D.val_reading _ ht, D.val_reading _ ht,
      D.point_pair f g ht])
  run_read e f _ ht := Subtype.ext (by
    rw [Subfamily.val_run, D.val_reading _ ht, D.val_reading _ ht, D.run_point e f ht])
  dist_read_of_refines h _ ht := by
    rw [← Subfamily.isometry_val.dist_eq, D.val_reading _ ht, D.val_reading _ ht,
      D.point_law h ht ht]
    ring
  flipPair := D.fold.rotate
  isometry_flipPair := D.fold.isometry_rotate
  wMap_flipPair := D.fold.wet_rotate
  flipPair_pack n x z := Subtype.ext (D.fold.turn_press_join x.1 z.1 n)
  tendsto_flipPair_iff := D.fold.detect

def transmission : Transmission E P B D.arena where
  toLink := D.link
  put x := late x.1
  isometry_put := isometry_late.comp Subfamily.isometry_val
  wMap_put := wMap_late.comp Subfamily.wMap_val
  put_pack x y := late_pack x.1 y.1
  put_run e x := late_run e x.1
  put_anchor X _ t := late_axis B X t
  lim_flipPair X _ n := by
    obtain ⟨g, hg⟩ := D.gate X n
    refine ⟨g, fun Y _ x _ h => ?_⟩
    have hx : Lim _ x.1 := h
    exact (hx.press (D.fold.turn n)).congr (Eventually.of_forall fun _ => (hg Y _).symm)

end Design
end OAI.NumberTheory.Transcendence.Schanuel.Broadcast
