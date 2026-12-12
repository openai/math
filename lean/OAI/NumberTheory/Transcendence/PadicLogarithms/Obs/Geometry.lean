module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Statement
public import OAI.NumberTheory.Transcendence.Tensor.Price.Width

/-!
# Geometry of one copy

Stations on a short horizontal rail just above chord midpoint. For
large scale `u` we use adjacent station distance u⁻³ and elevation
u⁻⁵. The corresponding triangle surcharge per bit is approximately
u⁻¹⁰; an error of u⁻¹¹ is acceptable (and we use the same tolerance
in other charges, for convenience).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Tensor Real

namespace Format

variable (f : Format)

abbrev u : ℝ := f.U

structure Big : Prop where
  large : 10^6 ≤ f.u

lemma logd : 0 ≤ logb 2 f.d :=
  logb_nonneg (by norm_num) ((by norm_num : (1:ℝ) ≤ 2).trans (by exact_mod_cast f.data))

instance : NeZero f.d := ⟨(lt_of_lt_of_le (by decide) f.data).ne'⟩

lemma stations_le : (f.n : ℝ) ≤ f.u := by
  linarith [f.logd, f.size]

def base : ℝ := f.n + logb 2 f.d

lemma base_le : f.base ≤ f.u / 2 := f.size

lemma two_le : 2 ≤ f.u := by
  have : (1:ℝ) ≤ f.n := by exact_mod_cast f.stations
  linarith [f.logd, f.size]

def gap := 1 / f.u ^ 10
def tol := 1 / f.u ^ 11
def space := 1 / f.u ^ 3
def rise := 1 / f.u ^ 5

lemma one : 1 ≤ f.u := (by norm_num : (1:ℝ) ≤ 2).trans f.two_le
lemma pos : 0 < f.u := zero_lt_one.trans_le f.one

lemma absorb {c : ℝ} {i j : ℕ} (hc : c ≤ f.u) (hij : i < j) :
    c * f.u ^ i ≤ f.u ^ j := by
  calc
    _ ≤ f.u * f.u ^ i := mul_le_mul_of_nonneg_right hc (pow_nonneg f.pos.le _)
    _ = f.u ^ (i+1) := (pow_succ' ..).symm
    _ ≤ _ := pow_le_pow_right₀ f.one hij

lemma Big.eat {f} (big : Big f) {c : ℝ} {i j : ℕ} (hc : c ≤ 10^6) (hij : i < j) :
    c * f.u ^ i ≤ f.u ^ j :=
  f.absorb (hc.trans big.large) hij

lemma Big.num {f} (big : Big f) {c : ℝ} (hc : c ≤ 10^6) : c ≤ f.u :=
  hc.trans big.large

lemma gap_pos : 0 < f.gap := one_div_pos.mpr (pow_pos f.pos _)
lemma gap_le : f.gap ≤ 1 := (div_le_one (pow_pos f.pos _)).mpr (one_le_pow₀ f.one)

lemma tol_pos : 0 < f.tol := one_div_pos.mpr (pow_pos f.pos _)
lemma tol_le : f.tol ≤ 1 := (div_le_one (pow_pos f.pos _)).mpr (one_le_pow₀ f.one)

lemma space_pos : 0 < f.space := one_div_pos.mpr (pow_pos f.pos _)
lemma space_le : f.space ≤ 1 := (div_le_one (pow_pos f.pos _)).mpr (one_le_pow₀ f.one)

lemma rise_pos : 0 < f.rise := one_div_pos.mpr (pow_pos f.pos _)
lemma rise_le : f.rise ≤ 1 := (div_le_one (pow_pos f.pos _)).mpr (one_le_pow₀ f.one)

lemma rise_sq : f.rise ^ 2 = f.gap := by unfold rise gap; ring
lemma u_mul_tol : f.u * f.tol = f.gap := by
  unfold tol gap
  have := f.pos
  field_simp
lemma tol_le_gap : f.tol ≤ f.gap := by
  rw [← f.u_mul_tol]
  exact le_mul_of_one_le_left f.tol_pos.le f.one

/-- Budget for pricing a single compressed copy. -/
def price := f.base + (f.n - 10 : ℝ) * f.gap

def pt (x y : ℝ) : Plane := !₂[x,y]

lemma dist_pt (w x y z : ℝ) : dist (pt w y) (pt x z) = √((w-x)^2 + (y-z)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_succ, pt, Real.dist_eq]

def src := pt 0 0
def dst := pt 1 0

abbrev Times := Fin (f.n+1)

def x (i : f.Times) : ℝ := 1/2 + (i : ℕ) * f.space

def chord (i : f.Times) := pt (f.x i) 0
def rail (i : f.Times) := pt (f.x i) f.rise
def station (j : Fin f.n) := f.rail j.succ

lemma x₀ : f.x 0 = 1 / 2 := by simp [x]
lemma x_last : f.x (Fin.last _) = 1/2 + f.n * f.space := rfl

lemma x_lower (i : f.Times) : 1/2 ≤ f.x i :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) f.space_pos.le)

lemma x_le (i : f.Times) : f.x i ≤ 3/4 := by
  have hu := f.pos
  have hi : (i : ℝ) ≤ f.u := (show (i : ℝ) ≤ f.n by exact_mod_cast Nat.lt_succ_iff.mp i.isLt).trans f.stations_le
  unfold x space
  field_simp
  nlinarith [show 4 ≤ f.u ^ 2 by nlinarith [f.two_le]]

lemma dist_src_dst : dist src dst = 1 := by norm_num [src, dst, dist_pt]

lemma src_chord (i : f.Times) : dist src (f.chord i) = f.x i := by
  have : 0 ≤ f.x i := (by norm_num : (0:ℝ) ≤ 1/2).trans (f.x_lower i)
  simp [src, chord, dist_pt, sqrt_sq this]

lemma dst_chord (i : f.Times) : dist dst (f.chord i) = 1 - f.x i := by
  have : 0 ≤ 1 - f.x i := by linarith [f.x_le i]
  simp [dst, chord, dist_pt, sqrt_sq this]

lemma vertical (i : f.Times) : dist (f.chord i) (f.rail i) = f.rise := by
  simp [rail, chord, dist_pt, sqrt_sq f.rise_pos.le]

lemma x_step (j : Fin f.n) : f.x j.castSucc - f.x j.succ = -f.space := by
  simp [x]; ring

lemma chord_step (j : Fin f.n) :
    dist (f.chord j.castSucc) (f.chord j.succ) = f.space := by
  simp [chord, dist_pt, x_step, sqrt_sq f.space_pos.le]

lemma rail_step (j : Fin f.n) :
    dist (f.rail j.castSucc) (f.rail j.succ) = f.space := by
  simp [rail, dist_pt, x_step, sqrt_sq f.space_pos.le]

lemma src_rail (i : f.Times) : dist src (f.rail i) ≤ f.x i + f.gap := by
  simp only [src, rail, dist_pt, zero_sub, neg_sq, f.rise_sq]
  refine (sqrt_le_iff).2 ⟨by linarith [f.x_lower i, f.gap_pos], ?_⟩
  nlinarith [f.x_lower i, f.gap_pos]

lemma dst_last :
    dist dst (f.rail (Fin.last _)) ≤ 1 - f.x (Fin.last _) + f.gap + 4*f.tol := by
  have h := f.x_le (Fin.last _)
  have e : (f.x (Fin.last _) - 1/2)*f.gap ≤ f.tol := by
    rw [f.x_last, add_sub_cancel_left]
    unfold gap tol space
    have := f.pos
    field_simp
    exact f.stations_le.trans (le_self_pow₀ f.one (by decide))
  simp only [dst, rail, dist_pt, zero_sub, neg_sq, f.rise_sq]
  refine (sqrt_le_iff).2 ⟨by linarith [f.tol_pos, f.gap_pos], ?_⟩
  nlinarith [f.tol_pos, sq_nonneg (f.gap + 4*f.tol)]

/-- Target surcharge, by reflecting the second leg. -/
lemma perim_station (j : Fin f.n) :
    1 + f.gap - f.tol ≤ perim3 src dst (f.station j) := by
  have h := dist_triangle src (f.station j) (pt 1 (2*f.rise))
  have flip : dist (f.station j) (pt 1 (2*f.rise)) = dist dst (f.station j) := by
    unfold station rail dst
    rw [dist_pt, dist_pt]
    congr 1
    ring
  rw [flip, dist_comm src (f.station _)] at h
  suffices 1 + 2*(f.gap - f.tol) ≤ dist src (pt 1 (2*f.rise)) by
    rw [perim3, dist_src_dst]; linarith
  rw [src, dist_pt, zero_sub, zero_sub, neg_sq, neg_sq, mul_pow, f.rise_sq]
  apply le_sqrt_of_sq_le
  have : f.gap ^ 2 ≤ f.tol := by
    unfold gap tol; have := f.pos; field_simp; exact one_le_pow₀ f.one
  nlinarith [f.tol_le_gap, f.tol_pos]

/-- Sites covering all external legs. -/
def sites := insert src (insert dst (Set.range f.station))

lemma width : Width f.sites 100 := by
  let p : Fin (f.n + 2 + 1) → Plane := Fin.cons dst (Fin.cons src f.rail)
  refine ((width_polygon p).subset ?_).mono ?_
  · rintro _ (rfl|rfl|⟨j,rfl⟩)
    · exact ⟨(0 : Fin (f.n + 2)).succ, by simp [p]⟩
    · exact ⟨0, by simp [p]⟩
    · exact ⟨j.succ.succ.succ, by simp [p, station]⟩
  rw [semiPerim, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [p, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    ← Fin.succ_castSucc, f.rail_step, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [dist_comm dst src, dist_src_dst, show Fin.last (f.n+2) =
    (Fin.last f.n).succ.succ from rfl, Fin.cons_succ, Fin.cons_succ,
    dist_comm _ dst]
  linarith [f.src_rail 0, f.dst_last, f.x_last, f.x₀, f.tol_le, f.gap_le]

def layout : Layout Plane f.Entry :=
  (Layout.atom src _).prod ((Layout.atom dst _).prod
    (Layout.pi fun j => Layout.atom (f.station j) Bit))

def raw : Layout Plane f.Raw := f.layout.pow f.t

lemma supp : f.layout.supp ⊆ f.sites := by
  refine (Layout.supp_prod ..).trans (Set.union_subset ?_
    ((Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)))
  · exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Or.inl rfl))
  · exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))
  · exact (Layout.supp_pi ..).trans (Set.iUnion_subset fun j =>
      (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Or.inr (Or.inr ⟨j,rfl⟩))))

lemma width_raw : Width f.raw.supp 100 :=
  f.width.subset ((Layout.supp_pow ..).trans f.supp)

lemma cast_t : (f.t : ℝ) = f.u ^ 100 := Nat.cast_pow _ _

lemma bits_word : bits f.Word = f.n := by
  rw [bits_fun]
  norm_num [Bit, bits]

lemma bits_end : bits f.End = f.base := by
  rw [bits_prod, f.bits_word]
  simp [bits, base]

lemma bits_entry : bits f.Entry ≤ 2*f.u := by
  rw [bits_prod, bits_prod f.End f.Word, f.bits_end, f.bits_word]
  linarith [f.base_le, f.stations_le]

lemma bits_raw : bits f.Raw ≤ f.u ^ 102 := by
  rw [bits_fun, Nat.card_fin, f.cast_t]
  calc
    _ ≤ f.u ^ 100 * (2*f.u) :=
      mul_le_mul_of_nonneg_left f.bits_entry (pow_nonneg f.pos.le _)
    _ = 2 * f.u ^ 101 := by ring
    _ ≤ _ := f.absorb f.two_le (by decide)

end Format

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
