module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Lattice
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympTools
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympScaleLP
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Box estimates

Here `mesh` is the last minimum. If it is small then the lattice is
equidistributed. To show small mesh we often use pressure: the point
count in a smaller cube around the origin, divided by the appropriate
power of the side. It dominates the density **and** the count at unit
scale. Moreover, by the minimum-product formulas, if the mesh is not
small then both are small compared with the pressure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair

open Arith Ultra MeasureTheory Fintype
open scoped Classical Finset

/-- Closed coordinate box (possibly empty). -/
structure Box (ι : Type) where
  lo : ι → ℝ
  hi : ι → ℝ

variable {ι : Type} {C D : Cut}

namespace Box

section

def area (B : Box ι) : Set (ι → ℝ) := Set.Icc B.lo B.hi

variable {x y : ι → ℝ} {B : Box ι}

lemma mem : x ∈ B.area ↔ ∀ i, x i ∈ Set.Icc (B.lo i) (B.hi i) :=
  forall_and.symm

def ball (x : ι → ℝ) (r : ℝ) : Box ι := ⟨fun i => x i - r, fun i => x i + r⟩
def cube (r : ℝ) : Box ι := ball 0 r

variable [Fintype ι]

variable {r : ℝ}

lemma bounded (B : Box ι) : Bornology.IsBounded B.area :=
  Metric.isBounded_Icc ..

lemma ball_area (x : ι → ℝ) (hr : 0 ≤ r) :
    (ball x r).area = Metric.closedBall x r := by
  ext
  simp only [mem, Set.mem_Icc, ball, Metric.mem_closedBall, dist_pi_le_iff hr, Real.dist_eq, abs_le]
  apply forall_congr'
  intro
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

lemma mem_cube (hr : 0 ≤ r) : x ∈ (cube r).area ↔ ‖x‖ ≤ r := by
  simp [cube, ball_area _ hr]

def vol (B : Box ι) : ℝ := volume.real B.area

lemma vol_nonneg (B : Box ι) : 0 ≤ B.vol := measureReal_nonneg

lemma vol_eq (B : Box ι) : B.vol = ∏ i, max (B.hi i - B.lo i) 0 := by
  simp [vol, area, measureReal_def, Real.volume_Icc_pi, ENNReal.toReal_ofReal']

lemma vol_ball (x : ι → ℝ) (hr : 0 ≤ r) :
    (ball x r).vol = (2*r) ^ card ι := by
  simp [vol_eq, ball, show ∀ a : ℝ, a+r-(a-r) = 2*r from fun _ => by ring,
    max_eq_left (show 0 ≤ 2*r by positivity)]

lemma vol_cube (hr : 0 ≤ r) : (cube r : Box ι).vol = (2*r) ^ card ι :=
  vol_ball _ hr

def size (B : Box ι) : ℝ := max ‖B.lo‖ ‖B.hi‖

lemma size_nn (B : Box ι) : 0 ≤ B.size := by unfold size; positivity

lemma lo_size (B : Box ι) (i : ι) : |B.lo i| ≤ B.size :=
  (norm_le_pi_norm B.lo i).trans <| le_max_left ..

lemma hi_size (B : Box ι) (i : ι) : |B.hi i| ≤ B.size :=
  (norm_le_pi_norm B.hi i).trans <| le_max_right ..

lemma norm_size (h : x ∈ B.area) : ‖x‖ ≤ B.size :=
  (pi_norm_le_iff_of_nonneg B.size_nn).mpr fun i =>
    abs_le.mpr ⟨(abs_le.mp (B.lo_size i)).1.trans (h.1 i),
      (h.2 i).trans (abs_le.mp (B.hi_size i)).2⟩

lemma size_ball (x : ι → ℝ) (r : ℝ) : (ball x r).size ≤ ‖x‖ + |r| := by
  have h : ‖x‖ + ‖(fun _ : ι => r)‖ ≤ ‖x‖ + |r| := by
    gcongr
    exact pi_norm_const_le r
  exact max_le ((norm_sub_le ..).trans h) ((norm_add_le ..).trans h)

def adjust (B : Box ι) (r : ℝ) : Box ι :=
  ⟨fun i => B.lo i - r, fun i => B.hi i + r⟩

lemma thick (h : x ∈ B.area) :
    Metric.closedBall x r ⊆ (B.adjust r).area := by
  intro y hy
  refine mem.mpr fun i => ?_
  obtain ⟨h₁, h₂⟩ := mem.mp h i
  have hy' : |y i - x i| ≤ r :=
    (norm_le_pi_norm (y-x) i).trans (by simpa [dist_eq_norm] using hy)
  rw [abs_le] at hy'
  simp only [adjust, Set.mem_Icc]
  constructor <;> linarith

lemma thin (h : x ∈ (B.adjust (-r)).area) :
    Metric.closedBall x r ⊆ B.area := by
  simpa [adjust] using (thick (r := r) h)

end

variable [Fintype ι] {B : Fam (Box ι)} {r : Fam ℝ} {x : Fam (ι → ℝ)}

def Moderate (C : Cut) (B : Fam (Box ι)) : Prop := B.size ≪[C] 1

lemma Moderate.size (h : Moderate C B) : B.size ≪[C] 1 := h

lemma Moderate.mono (h : Moderate C B) (h' : C ≤ D) : Moderate D B := h.size.mono h'

lemma Moderate.norm (h : Moderate C B) (hx : Ev (x ∈ B.area)) :
    ‖x‖ ≪[C] 1 :=
  (.trans (.of_norm_le (hx.mono fun _ => norm_size)) h.size)

lemma Moderate.length (h : Moderate C B) (i : ι) :
    max (B.hi i - B.lo i) 0 ≪[C] 1 := by
  scale_lp [h.size, always (B.lo_size i), always (B.hi_size i)]

lemma Moderate.vol (h : Moderate C B) : B.vol ≪[C] 1 := by
  simp only [vol_eq]
  exact Price.prod_bound fun i _ => h.length i

lemma moderate_ball (hx : ‖x‖ ≪[C] 1) (hr : r ≪[C] 1) :
    Moderate C (ball x r) := by
  unfold Moderate
  price [hx, hr, always (size_ball x r), always (ball x r).size_nn]

lemma moderate_cube (hr : r ≪[C] 1) :
    Moderate (ι := ι) C (cube r) :=
  moderate_ball (.const _) hr

lemma cube_vol (hr : Ev (0 ≤ r)) :
    (cube (ι := ι) r).vol ≍[base] r ^ card ι := by
  have h : 2*r ≍[base] r := by price
  exact .trans (.of_eq (hr.mono fun _ => vol_cube)) (h.pow _)

lemma Moderate.adjust_vol (h : Moderate C B) (hr : r ≪≪[C] 1) :
    (B.adjust r).vol - B.vol ≪≪[C] 1 := by
  simp only [vol_eq, adjust]
  apply Saving.trans_price (saving_sub_prod (fun _ => 1) (fun i _ => h.length i) ?_) (by
    simp only [Finset.prod_const_one]
    exact .refl _)
  intro i _
  refine saving_via |2*r| (.of_abs_le ?_) ?_
  · scale_lp
  · price [hr]

end Box

/-- A full lattice. -/
@[ext]
structure Lat (ι : Type) [Fintype ι] where
  sub : Submodule ℤ (ι → ℝ)
  disc : DiscreteTopology sub
  span : IsZLattice ℝ sub

attribute [instance] Lat.disc Lat.span

namespace Lat

variable [Fintype ι]

section

variable (L : Lat ι) (B : Box ι)

def dens := (ZLattice.covolume L.sub volume)⁻¹
def mu := latticeMin L.sub
def mesh := L.mu (card ι - 1)

lemma dens_pos : 0 < L.dens :=
  inv_pos.mpr (ZLattice.covolume_pos L.sub)

lemma mu_pos {i : ℕ} (hi : i < card ι) : 0 < L.mu i :=
  latticeMin_pos L.sub (by simpa)

lemma last_lt (ι : Type) [Fintype ι] [Nonempty ι] : card ι - 1 < card ι := by
  have := card_pos (α := ι)
  omega

lemma mesh_pos [Nonempty ι] : 0 < L.mesh :=
  L.mu_pos (last_lt _)

lemma mu_mesh {i : ℕ} (hi : i < card ι) : L.mu i ≤ L.mesh :=
  (discreteCost_lattice L.sub).minimum_mono (by omega) (by simp; omega)

def allPts := (finite_inter_discrete L.sub B.bounded).toFinset
def pts := (L.allPts B).erase 0
def countAll : ℝ := #(L.allPts B)
def count : ℝ := #(L.pts B)

variable {x : ι → ℝ}

@[simp] lemma mem_allPts : x ∈ L.allPts B ↔ x ∈ B.area ∧ x ∈ L.sub := by simp [allPts]
@[simp] lemma mem_pts : x ∈ L.pts B ↔ x ≠ 0 ∧ x ∈ B.area ∧ x ∈ L.sub := by simp [pts]

lemma count_nn : 0 ≤ L.count B := Nat.cast_nonneg _
lemma countAll_nn : 0 ≤ L.countAll B := Nat.cast_nonneg _
lemma count_le : L.count B ≤ L.countAll B :=
  Nat.cast_le.mpr <| Finset.card_le_card <| Finset.erase_subset ..

lemma countAll_le : L.countAll B ≤ L.count B + 1 := by
  unfold countAll count pts
  norm_cast
  rw [Finset.card_erase_eq_ite]
  split <;> omega

lemma countAll_eq : L.countAll B = (B.area ∩ L.sub).ncard := by
  rw [Set.ncard_eq_toFinset_card _ (finite_inter_discrete L.sub B.bounded)]
  rfl

variable {r : ℝ}

/-- Short-vector pressure at scale r. -/
def pressure (r : ℝ) := L.countAll (Box.cube r) / r ^ card ι

lemma cube_eq (hr : 0 ≤ r) :
    L.countAll (Box.cube r) = L.count (Box.cube r) + 1 := by
  unfold countAll count pts
  norm_cast
  refine (Finset.card_erase_add_one ?_).symm
  simp [Box.mem_cube hr, hr]

lemma pressure_eq (hr : 0 ≤ r) :
    L.pressure r = L.count (Box.cube r) / r ^ card ι + 1 / r ^ card ι := by
  rw [pressure, cube_eq _ hr, add_div]

lemma pressure_lb (hr : 0 ≤ r) :
    1 / r ^ card ι ≤ L.pressure r := by
  rw [pressure_eq _ hr]
  exact le_add_of_nonneg_left (div_nonneg (count_nn ..) (by positivity))

lemma pressure_pos (hr : 0 < r) : 0 < L.pressure r :=
  lt_of_lt_of_le (by positivity) (pressure_lb _ hr.le)

variable {L B}

lemma countAll_mono {L' : Lat ι} {B' : Box ι} (h : L.sub ≤ L'.sub)
    (h' : B.area ⊆ B'.area) : L.countAll B ≤ L'.countAll B' := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x
  simp only [mem_allPts]
  exact fun hx => ⟨h' hx.1, h hx.2⟩

lemma pressure_mono {L' : Lat ι} (h : L.sub ≤ L'.sub) (hr : 0 ≤ r) :
    L.pressure r ≤ L'.pressure r :=
  div_le_div_of_nonneg_right (countAll_mono h le_rfl) (by positivity)

variable (L B) [gon : GonLaws.{0}]
include gon

lemma pressure_bounds (hr : 0 < r) :
    let P := ∏ i ∈ Finset.range (card ι), max r⁻¹ (L.mu i)⁻¹
    let K := gonError (card ι)
    P ≤ K * L.pressure r ∧ L.pressure r ≤ K * P := by
  let q := ∏ i ∈ Finset.range (card ι), max 1 (r / L.mu i)
  have he : ∏ i ∈ Finset.range (card ι), max r⁻¹ (L.mu i)⁻¹ = q / r^card ι := by
    unfold q
    rw [show r^card ι = ∏ _i ∈ Finset.range (card ι), r by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← max_div_div_right hr.le, one_div]
    congr 1
    field_simp
  dsimp only
  rw [he, pressure, countAll_eq, Box.cube, Box.ball_area _ hr.le, ← mul_div_assoc, ← mul_div_assoc]
  simp_rw [div_le_div_iff_of_pos_right (pow_pos hr _)]
  exact GonLaws.count _ _ hr.le

lemma box_bounds :
    let r := gonError (card ι) * L.mesh
    (B.adjust (-r)).vol * L.dens ≤ L.countAll B ∧
      L.countAll B ≤ (B.adjust r).vol * L.dens := by
  intro r
  rw [countAll_eq, dens, ← div_eq_mul_inv, ← div_eq_mul_inv]
  have h := ZLattice.covolume_pos L.sub volume
  rw [div_le_iff₀ h, le_div_iff₀ h]
  exact ⟨GonLaws.volume_le_count _ B.bounded (fun _ => Box.thin),
    GonLaws.count_le_volume _ (B.adjust r).bounded (fun _ => Box.thick)⟩

end

private lemma comparable_of_bounds {x y : Fam ℝ} {K : ℝ}
    (hk : 0 < K) (hx : Ev (0 < x)) (h : Ev (y ≤ K*x ∧ x ≤ K*y)) :
    x ≍[base] y := by
  scale_lp [hk, hx, h]

variable (L : Fam (Lat ι)) {B : Fam (Box ι)} {r s : Fam ℝ} [gon : GonLaws.{0}]

include gon

lemma pressure_prod (hr : Ev (0 < r)) :
    L.pressure r ≍[base] ∏ i ∈ Finset.range (card ι), max r⁻¹ (L.mu i)⁻¹ :=
  comparable_of_bounds (lt_of_lt_of_le zero_lt_one (gonError_ge _))
    (hr.mono fun _ => pressure_pos _) (hr.mono fun _ => pressure_bounds _)

lemma dens_prod :
    L.dens ≍[base] ∏ i ∈ Finset.range (card ι), (L.mu i)⁻¹ := by
  simp only [dens, Finset.prod_inv_distrib]
  exact Comparable.inv (comparable_of_bounds (lt_of_lt_of_le zero_lt_one (gonError_ge _))
    (always (ZLattice.covolume_pos L.sub volume)) (always (GonLaws.covolume L.sub)))

lemma dens_pressure (hr : Ev (0 < r)) :
    L.dens ≪[base] L.pressure r := by
  refine (dens_prod L).1.trans (.trans (Price.prod ?_) (pressure_prod L hr).2)
  intro i hi
  scale_lp [always (L.mu_pos (Finset.mem_range.mp hi)), hr]

lemma pressure_mesh (hr : Ev (0 < r)) (hm : L.mesh ≪[C] r) :
    L.pressure r ≪[C] L.dens := by
  refine (pressure_prod L hr).1.of_base.trans (.trans (Price.prod ?_) (dens_prod L).2.of_base)
  intro i hi
  replace hi := Finset.mem_range.mp hi
  scale_lp [always (L.mu_mesh hi), always (L.mu_pos hi), hr, hm]

lemma pressure_scale (hr : Ev (0 < r)) (hs : Ev (0 < s)) (h : r ≪[C] s) :
    L.pressure s ≪[C] L.pressure r := by
  refine (pressure_prod L hs).1.of_base.trans
    (.trans (Price.prod ?_) (pressure_prod L hr).2.of_base)
  intro i hi
  scale_lp [always (L.mu_pos (Finset.mem_range.mp hi)), hr, hs, h]

lemma countAll_pressure (hB : Box.Moderate C B) :
    L.countAll B ≪[C] L.pressure 1 := by
  let a : Fam ℝ := B.size + 1
  have ha : Ev (0 < a) ∧ a ≍[C] 1 := by
    scale_lp [hB.size, always B.size_nn, always (le_add_of_nonneg_left B.size_nn (a := (1:ℝ)))]
      unfold [a]
  have h : Ev (L.countAll B ≤ L.pressure a * a ^ card ι) := by
    filter_upwards [ha.1] with _ hp
    rw [pressure, div_mul_cancel₀ _ (by positivity)]
    apply countAll_mono le_rfl
    intro x hx
    exact (Box.mem_cube hp.le).mpr ((Box.norm_size hx).trans (le_add_of_nonneg_right zero_le_one))
  price [pressure_scale L (always zero_lt_one) ha.1 ha.2.2, ha.2.1.pow_bound (card ι), h,
    always (L.countAll_nn B)]

lemma dense_countAll_price (hB : Box.Moderate C B) (hm : L.mesh ≪[C] 1) :
    L.countAll B ≪[C] L.dens :=
  (countAll_pressure L hB).trans (pressure_mesh _ (always zero_lt_one) hm)

omit gon in
lemma count_price (B : Fam (Box ι)) : L.count B ≪[C] L.countAll B :=
  .of_le (always (count_nn ..)) (always (count_le ..))

lemma dense_count_price (hB : Box.Moderate C B) (hm : L.mesh ≪[C] 1) :
    L.count B ≪[C] L.dens :=
  (count_price L B).trans (dense_countAll_price L hB hm)

lemma mu_pressure {i : ℕ} (hi : i < card ι) :
    (L.mu i)⁻¹ ≪[base] L.pressure 1 := by
  refine Price.trans ?_ (pressure_prod _ (always zero_lt_one)).2
  refine .of_le (always (inv_nonneg.mpr (L.mu_pos hi).le)) (always ?_)
  intro
  simp only [inv_one]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hi)]
  refine (le_max_right 1 _).trans (le_mul_of_one_le_left (by positivity) ?_)
  exact Finset.one_le_prod₀ fun _ _ => le_max_left ..

variable [Nonempty ι]

lemma pressure_saving (hr : Ev (0 < r)) (hs : Ev (0 < s))
    (h : r ≪≪[C] s) (hm : r ≪≪[C] L.mesh) :
    L.pressure s ≪≪[C] L.pressure r := by
  refine (pressure_prod L hs).1.of_base.trans_saving
    (.trans_price ?_ (pressure_prod L hr).2.of_base)
  simp only [← Finset.prod_erase_mul (Finset.range (card ι)) _
    (Finset.mem_range.mpr (last_lt ι))]
  refine Price.mul_saving (Price.prod ?_) ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
    scale_lp [always (L.mu_pos hi'), hr, hs, h]
  · scale_lp [always L.mesh_pos, hr, hs, h, hm] unfold [mesh]
  · filter_upwards [hr] with _ hp
    exact (Finset.prod_pos (fun _ _ => (inv_pos.mpr hp).trans_le (le_max_left ..))).ne'

lemma mesh_of_pressure (hr : Ev (0 < r)) (hp : L.pressure r ≪[C] L.dens) :
    L.mesh ≪[C] r := by
  by_contra hm
  have h := always L.mesh_pos
  exact pressure_saving _ hr h hm hm (hp.trans (dens_pressure _ h).of_base)

lemma dense_large (hm : L.mesh ≪≪[C] 1) : 1 ≪≪[C] L.dens := by
  have hp : L.mesh⁻¹ ≪[base] L.pressure 1 := mu_pressure L (last_lt _)
  price [hp, hm, always L.mesh_pos, pressure_mesh L (always zero_lt_one) hm.price]

omit [Nonempty ι] in
lemma dense_countAll (hB : Box.Moderate C B) (hm : L.mesh ≪≪[C] 1) :
    L.countAll B - B.vol * L.dens ≪≪[C] L.dens := by
  let δ : Fam ℝ := gonError (card ι) * L.mesh
  have hδ : δ ≪≪[C] 1 := hm.const_mul _
  have sandwich : Ev
      (((B.adjust (-δ)).vol - B.vol)*L.dens ≤ L.countAll B - B.vol * L.dens ∧
       L.countAll B - B.vol * L.dens ≤ ((B.adjust δ).vol - B.vol)*L.dens) :=
    always (by simp only [sub_mul, sub_le_sub_iff_right]; exact L.box_bounds B)
  scale_lp [hB.adjust_vol hδ, hB.adjust_vol hδ.neg, sandwich, always L.dens_pos]

lemma dense_count (hB : Box.Moderate C B) (hm : L.mesh ≪≪[C] 1) :
    L.count B - B.vol * L.dens ≪≪[C] L.dens := by
  have h : L.count B - L.countAll B ≪[base] 1 := by
    refine Price.of_abs_le (always ?_)
    intro
    rw [abs_le]
    constructor <;> linarith [L.count_le B, L.countAll_le B]
  simpa only [sub_add_sub_cancel] using
    (h.of_base.trans_saving (dense_large L hm)).add (dense_countAll L hB hm)

lemma discrepancy_pressure (hB : Box.Moderate C B) (hr : Ev (0 < r))
    (h : r ≪≪[C] 1) :
    L.count B - B.vol * L.dens ≪≪[C] L.pressure r := by
  by_cases hm : L.mesh ≪≪[C] 1
  · exact (dense_count L hB hm).trans_price (dens_pressure L hr).of_base
  have hp := pressure_saving L hr (always zero_lt_one) h
    (h.trans_price (not_saving.mp hm))
  price [hp, countAll_pressure L hB, count_price (C := C) L B, hB.vol,
    dens_pressure L (always zero_lt_one)]

lemma sparse_sub (hB : Box.Moderate C B) (hm : L.mesh ≪≪[C] 1)
    (L' : Fam (Lat ι)) (hsub : Ev (L'.sub ≤ L.sub)) (hd : L'.dens ≪≪[C] L.dens) :
    L'.count B ≪≪[C] L.dens := by
  have hr := always L.mesh_pos
  have h : L'.pressure L.mesh ≪[C] L.pressure L.mesh :=
    .of_le (always (L'.pressure_pos L.mesh_pos).le)
      (hsub.mono fun _ hi => pressure_mono hi (mesh_pos _).le)
  have h₁ := (discrepancy_pressure L' hB hr hm).trans_price
    (h.trans (pressure_mesh L hr (.refl _)))
  simpa using h₁.add (hB.vol.mul_saving_bound hd)

/-- If the density is moderate, the cost of trimming very high counts
is small compared with a pressure using only nonzero points. -/
lemma trim (hB : Box.Moderate C B) (hd : L.dens ≪[C] 1)
    {T : Fam ℝ} (hr : Ev (0 < r)) (h : r ≪≪[C] 1) (ht : Ev (0 < T))
    (hT : 1 / r ^ card ι ≪[C] T) :
    L.count B - min (L.count B) T ≪≪[C] 1 + L.count (Box.cube r) / r ^ card ι := by
  have cnn := always (L.count_nn (Box.cube r))
  by_cases hs : Ev (T < L.count B)
  case neg => scale_lp [hs, hr, cnn]
  have h₁ := discrepancy_pressure L hB hr h
  have h₂ : Ev (L.pressure r = L.count (Box.cube r) / r ^ card ι + 1 / r ^ card ι) :=
    hr.mono fun _ hi => pressure_eq _ hi.le
  have h₃ : 1 ≪≪[C] T := by
    simpa only [one_pow] using
      (show (1:ℝ) ^ card ι ≪≪[C] T by price [hr, hT, h.pow (card_pos (α := ι))])
  scale_lp [hr, hT, hd, ht, cnn, hs, h₁, h₂, h₃, hB.vol]

end Lat

/-! ## Coordinates -/

namespace Lat

open Module

variable [Fintype ι] {G : Type*} [AddCommGroup G]

/-- Additive on the lattice (values outside unrestricted). -/
def Lin (L : Lat ι) (f : (ι → ℝ) → G) : Prop :=
  ∀ ⦃x y⦄, x ∈ L.sub → y ∈ L.sub → f (x+y) = f x + f y

section

variable {L L' : Lat ι} {f : (ι → ℝ) → G} {x : ι → ℝ}

lemma Lin.mono (h : L.Lin f) (hle : L'.sub ≤ L.sub) : L'.Lin f :=
  fun _ _ hx hy => h (hle hx) (hle hy)

lemma Lin.zero (h : L.Lin f) : f 0 = 0 := by
  simpa using h L.sub.zero_mem L.sub.zero_mem

def Lin.hom (h : L.Lin f) : L.sub →+ G where
  toFun x := f x
  map_zero' := h.zero
  map_add' x y := h x.property y.property

lemma Lin.hom_apply (h : L.Lin f) (x) : h.hom x = f x := rfl

lemma Lin.zsmul (h : L.Lin f) (n : ℤ) (hx : x ∈ L.sub) :
    f (n • x) = n • f x := map_zsmul h.hom n ⟨x,hx⟩

lemma Lin.mul {f : (ι → ℝ) → ℤ} (h : L.Lin f) (n : ℤ) (hx : x ∈ L.sub) :
    f (n • x) = n * f x := by rw [h.zsmul n hx, smul_eq_mul]

end

variable [GonLaws.{0}]

section

variable (L : Lat ι) (i : ι)

def basis : Basis ι ℤ L.sub := (GonLaws.basis L.sub (equivFin ι)).choose

def col (i : ι) : ι → ℝ := L.basis i

lemma col_mem : L.col i ∈ L.sub := (L.basis i).property

lemma col_ne : L.col i ≠ 0 := fun h => L.basis.ne_zero i (Subtype.ext h)

lemma col_bound : ‖L.col i‖ ≤ gonError (card ι) * L.mesh :=
  ((GonLaws.basis L.sub (equivFin ι)).choose_spec i).1.trans <|
    mul_le_mul_of_nonneg_left (L.mu_mesh (equivFin ι i).isLt)
      (zero_le_one.trans (gonError_ge _))

def coord (x : ι → ℝ) : ι → ℤ :=
  if h : x ∈ L.sub then L.basis.equivFun ⟨x,h⟩ else 0

lemma coord_apply (x : L.sub) :
    L.coord x = L.basis.equivFun x := by simp [coord]

lemma lin_coord : L.Lin L.coord := by
  intro x y hx hy
  rw [coord, dite_eq_left (L.sub.add_mem hx hy), coord, dite_eq_left hx, coord, dite_eq_left hy, ← map_add]
  rfl

lemma coord_col [DecidableEq ι] : L.coord (L.col i) = Pi.single i 1 := by
  simp [col, coord_apply, Basis.equivFun_apply]
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

lemma coord_bound (x : ι → ℝ) :
    L.mu (equivFin ι i) * |(L.coord x i : ℝ)| ≤ gonError (card ι) * ‖x‖ := by
  by_cases hx : x ∈ L.sub
  · lift x to L.sub using hx
    rw [coord_apply, Basis.equivFun_apply, ←Basis.ofZLatticeBasis_repr_apply ℝ]
    exact ((GonLaws.basis L.sub (equivFin ι)).choose_spec i).2 _
  · simp [coord, hx]
    exact mul_nonneg (zero_le_one.trans (gonError_ge _)) (norm_nonneg x)

variable (v : ι → ℤ)

def vec (v : ι → ℤ) : ι → ℝ := L.basis.equivFun.symm v

lemma vec_mem : L.vec v ∈ L.sub := (L.basis.equivFun.symm v).property

lemma coord_vec : L.coord (L.vec v) = v := by rw [vec, coord_apply, LinearEquiv.apply_symm_apply]

lemma vec_coord {x : ι → ℝ} (hx : x ∈ L.sub) : L.vec (L.coord x) = x := by
  simp [coord, hx, vec]

lemma vec_zero : L.vec 0 = 0 := by simp [vec]

def vecReal : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (L.basis.ofZLatticeBasis ℝ L.sub).equivFun.symm.toLinearMap

lemma vecReal_apply :
    L.vecReal (fun i => (v i : ℝ)) = L.vec v := by
  funext i
  simp [vecReal, vec, Basis.equivFun_symm_apply]

lemma Lin.on_vec {L : Lat ι} {k : (ι → ℝ) → ℤ} (h : L.Lin k) (v : ι → ℤ) :
    k (L.vec v) = (fun i => k (L.col i)) ⬝ᵥ v := by
  rw [vec, ← h.hom_apply, Basis.equivFun_symm_apply, map_sum]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul, smul_eq_mul, mul_comm, Lin.hom_apply]
  rfl

lemma Lin.on_point {L : Lat ι} {k : (ι → ℝ) → ℤ} (h : L.Lin k) {x : ι → ℝ}
    (hx : x ∈ L.sub) :
    k x = (fun i => k (L.col i)) ⬝ᵥ L.coord x := by
  rw [← h.on_vec, vec_coord _ hx]

end

lemma col_price (L : Fam (Lat ι)) (i : Fam ι) :
    ‖L.col i‖ ≪[base] L.mesh := by
  price [always (L.col_bound i), always (norm_nonneg (L.col i))]

lemma coord_price (L : Fam (Lat ι)) (hm : L.mesh ≪[C] 1)
    (x : Fam (ι → ℝ)) (i : ι) :
    ↑(L.coord x i) ≪[C] ‖x‖ * L.dens := by
  price [always (L.coord_bound i x), always (L.mu_pos (equivFin ι i).isLt),
    mu_pressure L (equivFin ι i).isLt, pressure_mesh L (always zero_lt_one) hm]

end Lat

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair
