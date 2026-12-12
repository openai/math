module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Tilt
public import OAI.NumberTheory.Transcendence.Tensor.Dual.TorusInterpolation
import OAI.NumberTheory.Transcendence.Tensor.Price.Width
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Tilted price upper bounds

We implement the network analyses of paper 1 S.4, but with twice
the slope parameter. Compare Sensor.RawPrice for a similar
calculation with different geometry/layout; we share the TP
machinery (Band and the sharp sum bound in particular).

* Any placement of the two outer memory ports. In a merged layout
  (both at hub), price a cell sum. In the split layout (at rail
  ends), use rank.
* Close either layout into the output format, charging for any
  necessary memory wires plus catalyst.

We get bounds on individual summands in any description of a
terminal corrected production (via a cell sum and terms using
rank corrections), as well as on arbitrary production. We also give controlled lifts
of terminal productions, for torus interpolation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open Site point
namespace Shape

variable {p : Levels} {s : Shape p} {m : ℕ}

lemma bits_fin {n : ℕ} : bits (Fin n) = lg n := by rw [bits_eq, Fintype.card_fin]

lemma bits_le_lg {n : ℕ} {M : ℝ} (h : n ≤ M) (hM : 1 ≤ M) :
    bits (Fin n) ≤ lg M := by
  rcases n with _|n
  · rw [bits_fin, Nat.cast_zero, lg, Real.logb_zero]
    exact Real.logb_nonneg (by norm_num) hM
  rw [bits_le_iff, Fintype.card_fin, pow_lg (by linarith)]
  exact h

/-! ## Closing -/

def setting (s : Shape p) (loc : Bool → Plane) : Layout Plane s.Seam :=
  (Layout.pi (fun i => Layout.atom (p.place (chord i)) _)).prod <|
    Layout.pi fun i => (Layout.atom (loc i) _).prod (Layout.atom (p.place hub) _)

def merged (s : Shape p) := setting s fun _ => p.place hub
def splitSetting (s : Shape p) := setting s fun i => p.place (rail i)

lemma Bounds.closing (h : s.Bounds m) {loc : Bool → Plane} {d : ℝ}
    (hd : ∀ i, dist (loc i) (p.place (rail i)) = d)
    {v q} (hv : TP (setting s loc) v q) (t : s.Stops ℂ) :
    TP s.layout (s.close v t) (q + (2*d*lg s.M + lg p.J)) := by
  let R : Layout Plane s.Route := (setting s loc).prod (Layout.atom (p.place hub) _)
  let L := s.layout.prod R
  have main : TP L (fun z => v z.2.1) q := hv.pull (fun _ _ _ e => e.2.1)

  -- Supply plugs to the stops.
  let toll (x : Site) := match x with
    | rail _ => d*lg s.M + (1/2)*lg p.J
    | _ => 0
  have supply (x) : Band L (p.place x) (fun z => s.plug z.2 x) (toll x) := by
    cases x with
    | chord i => exact Layout.At.band (fun _ _ e => e.2.1.1 i rfl)
    | hub =>
      refine Layout.At.band (fun _ _ e => funext fun i => Prod.ext ?_ ?_)
      · exact (e.2.1.2 i).2 rfl
      · exact congrFun (e.2.2 rfl) i
    | rail i =>
      have out_ : L.At (loc i) (fun z => (z.2.1.2 i).1) :=
        fun _ _ e => (e.2.1.2 i).1 rfl
      have cat : L.At (p.place hub) (fun z => z.2.2 i) :=
        fun _ _ e => congrFun (e.2.2 rfl) i
      refine ((out_.band_send _).prod (cat.band_send _)).mono ?_
      have eh : dist (p.place hub) (p.place (rail i)) = 1/2 :=
        (dist_comm ..).trans (rail_hub i)
      dsimp only [toll]
      rw [eh, bits_fin (n := p.J), ← hd i]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (bits_le_lg (h.valid.out_le i) h.valid.M_one) dist_nonneg) le_rfl
  have stop x : TP L (fun z => t x (s.atSite z.1 x) (s.plug z.2 x)) (toll x) := by
    have a : L.At (p.place x) (fun z => s.atSite z.1 x) :=
      fun _ _ e => funext fun I => e.1 I.val ⟨x, I.property⟩ rfl
    exact ((a.band.prod (supply x)).tp (Function.uncurry (t x))).mono (zero_add _).le
  have total : ∑ x, toll x = 2*d*lg s.M + lg p.J := by
    rw [sum_site, Fintype.sum_bool, Fintype.sum_bool]
    dsimp [toll]
    ring
  rw [← total]
  exact (main.mul (TP.prod fun x _ => stop x)).contract

/-! ## Chord distances -/

def inside (i : Bool) (r : ℝ) : Plane := !₂[if i then 1-r else r, 0]
def center : Plane := !₂[1/2, 0]

lemma dist_inside (i : Bool) {r t : ℝ} (h : r ≤ t) :
    dist (inside i r) (inside i t) = t-r := by
  rw [← sq_eq_sq₀ dist_nonneg (sub_nonneg.mpr h), inside, inside, dist_sq]
  cases i <;> simp
  ring

lemma inside_zero (p : Levels) (i) : p.place (chord i) = inside i 0 := by
  cases i <;> simp [inside, Levels.place, point]

lemma inside_center (i) : center = inside i (1/2) := by
  cases i <;> norm_num [center, inside]

lemma vertical (p : Levels) :
    dist center (p.place hub) = ht (2*p.γ) := by
  rw [← sq_eq_sq₀ dist_nonneg ht_nonneg, center, Levels.place, point, dist_sq]
  simp

/-! ## Rank pricing -/

lemma rank_distance (h : p.Valid) (i) :
    dist (p.place (rail i)) (inside i (1/6)) ≤ 1/6 + 7*p.γ ∧
    dist (p.place hub) (inside i (1/3)) ≤ 1/6 + 7*p.γ := by
  have := h.γ_pos
  unfold inside Levels.place point
  constructor <;>
    rw [← sq_le_sq₀ dist_nonneg (by positivity), dist_sq, sub_zero, ht_sq h.tilt_nn] <;>
    split <;> linarith [sq_nonneg p.γ]

lemma Bounds.gate (h : s.Bounds m) (i : Bool)
    (g : Matrix (s.Row i) (s.Col i) ℂ) {d : ℝ}
    (hr : g.rank ≤ (2:ℝ)^(-d) * (s.N*s.M)) :
    TP ((splitSetting s).prod (Layout.atom center s.Mid))
      (fun z => g (z.1.1 i, (z.1.2 i).1) (z.2, (z.1.2 i).2))
      ((lg s.N + lg s.M)/2 + 14*p.γ*lg s.M - d/6) := by
  by_cases hz : g.rank = 0
  · rw [MatrixApprox.LowRank.eq_zero (A := g)
        (by simp [MatrixApprox.LowRank,hz])]
    exact TP.zero _ _
  have rankBits : bits (Fin g.rank) ≤ -d + (lg s.N + lg s.M) := by
    have : NeZero g.rank := ⟨hz⟩
    rwa [bits_le_iff, Fintype.card_fin, Real.rpow_add (by norm_num : (0:ℝ)<2),
      Real.rpow_add (by norm_num : (0:ℝ)<2), pow_lg h.N_pos, pow_lg h.M_pos]
  obtain ⟨a,b,e⟩ := MatrixApprox.factor_rank g
  let A := inside i (1/6)
  let B := inside i (1/3)
  let L := ((splitSetting s).prod (Layout.atom center s.Mid)).prod
    (Layout.atom A (Fin g.rank))
  have row1 : L.At (p.place (chord i)) (fun z => z.1.1.1 i) :=
    fun _ _ h' => h'.1.1.1 i rfl
  have row2 : L.At (p.place (rail i)) (fun z => (z.1.1.2 i).1) :=
    fun _ _ h' => (h'.1.1.2 i).1 rfl
  have col1 : L.At center (fun z => z.1.2) := fun _ _ h' => h'.1.2 rfl
  have col2 : L.At (p.place hub) (fun z => (z.1.1.2 i).2) :=
    fun _ _ h' => (h'.1.1.2 i).2 rfl
  have tag : L.At A Prod.snd := fun _ _ h' => h'.2 rfl
  have ta := (((row1.band_send A).prod (row2.band_send A)).prod tag.band).tp
    (fun u => a u.1 u.2)
  have tb := ((tag.band_send B).prod ((col1.band_send B).prod (col2.band_send B))).tp
    (fun u => b u.1 u.2)
  rw [← e]
  apply (ta.mul tb).contract.mono
  have x := rank_distance h.pValid i
  unfold A B
  rw [inside_zero, dist_inside _ (by norm_num),
    dist_comm center, inside_center i, dist_inside _ (by norm_num), dist_inside _ (by norm_num)]
  have nn : 0 ≤ 1/6 + 7*p.γ := dist_nonneg.trans x.1
  linarith only [
    rankBits,
    bits_le_lg (h.valid.state_le i) h.valid.N_one,
    bits_le_lg h.valid.middle_le h.valid.N_one,
    mul_le_mul x.1 (bits_le_lg (h.valid.out_le i) h.valid.M_one) (bits_nonneg _) nn,
    mul_le_mul x.2 (bits_le_lg (h.valid.in_le i) h.valid.M_one) (bits_nonneg _) nn]

lemma slope_cap (h : p.Valid) (t : ℝ) :
    p.γ * lg (p.C * p.k^t) = p.γ*lg p.C + t*p.G := by
  rw [lg, Real.logb_mul h.C_pos.ne' (Real.rpow_pos_of_pos h.k_pos _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos h.k_pos, ← h.slope_k]
  ring

lemma slope_le (h : p.Valid) {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : x ≤ p.C * p.k^t) :
    p.γ * lg x ≤ p.γ*lg p.C + t*p.G := by
  rw [← slope_cap h]
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hx ht)
    h.γ_pos.le

lemma Bounds.overhead (h : s.Bounds m) :
    28 * p.γ * lg s.M ≤ p.P*p.G/2 := by
  have hp := h.pValid
  have e : p.γ*lg p.C ≤ p.C*p.G := by
    linarith [hp.dim, mul_le_mul hp.slope hp.lg_C_le hp.lg_C_nonneg (by norm_num),
      mul_le_mul_of_nonneg_left hp.G_large hp.C_pos.le]
  have b : 56 * (p.C+p.b+p.h) ≤ p.P := by
    linarith [hp.P_bound,hp.dim,hp.bread,hp.hexchange]
  linarith only [slope_le hp h.M_pos h.valid.M_le, e,
    mul_le_mul_of_nonneg_right b hp.G_pos.le]

lemma Bounds.rank_any (h : s.Bounds m) {K : Type} [Field K]
    (g : s.Gates K) (i) : (g i).rank ≤ s.N*s.M := by
  refine le_trans (Nat.cast_le.mpr (Matrix.rank_le_card_height _)) ?_
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin, Fintype.card_fin]
  exact mul_le_mul (h.valid.state_le i) (h.valid.out_le i) (by positivity) h.N_pos.le

lemma Bounds.with_rank (h : s.Bounds m) (g : s.Gates ℂ) (t : s.Stops ℂ) {i d}
    (hr : (g i).rank ≤ (2:ℝ)^(-d) * (s.N*s.M)) :
    TP s.layout (s.output g t) (s.baseline + p.P*p.G/2 - d/6) := by
  let cut (j) := if j = i then d else 0
  have r (j) : (g j).rank ≤ (2:ℝ)^(-cut j) * (s.N*s.M) := by
    unfold cut
    split
    · subst j; exact hr
    · rw [neg_zero, Real.rpow_zero, one_mul]
      exact h.rank_any _ _
  have seamCost := (TP.prod (s := Finset.univ)
    (fun j _ => h.gate j (g j) (r j))).contract
  refine (h.closing (fun _ => dist_self _) seamCost t).mono ?_
  rw [Fintype.sum_bool]
  have : cut true + cut false = d := by cases i <;> simp [cut]
  unfold baseline
  linarith [h.overhead]

lemma Bounds.better (h : s.Bounds m) :
    s.baseline + p.η*p.G + 500 ≤ s.benchmark := by
  unfold benchmark
  have hp := h.pValid
  have : 2 ≤ 2 * (p.b + 2*p.h) := by linarith [hp.bread,hp.hexchange]
  linarith only [mul_le_mul_of_nonneg_right this hp.G_pos.le,
    mul_le_mul_of_nonneg_right hp.gap_le hp.G_pos.le, hp.G_large]

lemma Bounds.tp_low (h : s.Bounds m) (g : s.Gates ℂ) (t : s.Stops ℂ) {i}
    (hr : (g i).rank ≤ p.s * (s.N*s.M)) :
    TP s.layout (s.output g t) (s.benchmark - p.η*p.G - 500) := by
  rw [Levels.s, neg_mul, neg_mul] at hr
  apply (h.with_rank g t hr).mono
  have hp := h.pValid
  linarith [h.better, hp.G_pos, mul_pos hp.P_pos hp.G_pos]

public lemma Bounds.tp_produce (h : s.Bounds m) (z : s.Raw → ℂ) :
    TP s.layout (produce z) (s.benchmark + p.P*p.G) := by
  have rank (j) : (rawG z j false).rank ≤ (2:ℝ)^(-(0:ℝ)) * (s.N*s.M) := by
    rw [neg_zero, Real.rpow_zero, one_mul]
    exact h.rank_any _ _
  apply (TP.sum h.width (fun j => h.with_rank _ (rawT z j) (rank j))).mono
  rw [bits_bool]
  have hp := h.pValid
  linarith [h.better, mul_pos hp.P_pos hp.G_pos, mul_pos hp.gap hp.G_pos]

/-! ## Cell pricing -/

lemma merged_width (hp : p.Valid) (s : Shape p) :
    Width (merged s).supp (1 + 2*p.γ) := by
  have v := width_triangle (p.place (chord false)) (p.place (chord true)) (p.place hub)
  refine (v.subset ?_).mono ?_
  · rintro x ⟨_,_,e⟩
    by_contra hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    have hn i : x ≠ p.place (chord i) := Bool.rec hx.1 hx.2.1 i
    exact e ⟨fun i he => (hn i he).elim,
      fun _ => ⟨fun he => (hx.2.2 he).elim, fun he => (hx.2.2 he).elim⟩⟩
  · have d : dist (p.place (chord false)) (p.place (chord true)) = 1 :=
      chord_chord false
    rw [perim3, d, dist_comm (p.place hub), Levels.place,
      chord_hub hp.tilt_nn, chord_hub hp.tilt_nn]
    linarith

lemma merged_cell (hp : p.Valid) {c : Cell} (f : s.Fill c ℂ) :
    TP (merged s) (s.cell f)
      (lg c.n + (1+4*p.γ)*lg c.r + ht (2*p.γ)*lg c.D) := by
  let v := p.place hub
  let M : Layout Plane c.Plan :=
    ((Layout.atom center _).prod (Layout.atom v _)).prod (Layout.atom center _)
  let L := (merged s).prod M
  have state i : L.At (p.place (chord i)) (fun z => z.1.1 i) :=
    fun _ _ e => e.1.1 i rfl
  have mem : L.At v (fun z => z.1.2) :=
    fun _ _ e => funext fun i => Prod.ext ((e.1.2 i).1 rfl) ((e.1.2 i).2 rfl)
  have n : L.At center (fun z => z.2.1.1) := fun _ _ e => e.2.1.1 rfl
  have u : L.At v (fun z => z.2.1.2) := fun _ _ e => e.2.1.2 rfl
  have d : L.At center (fun z => z.2.2) := fun _ _ e => e.2.2 rfl
  have end_ i :
      TP L (fun z => f.atEnd i (z.1.1 i) (z.2.1.1 i) (z.2.1.2 i))
        (1/2 * lg c.n + (1/2+2*p.γ) * lg c.r) := by
    have ni : L.At center (fun z => z.2.1.1 i) := fun _ _ e => congrFun (n _ _ e) i
    have ui : L.At v (fun z => z.2.1.2 i) := fun _ _ e => congrFun (u _ _ e) i
    refine (((state i).band.prod ((ni.band_send _).prod (ui.band_send _))).tp
      (fun a => f.atEnd i a.1 a.2.1 a.2.2)).mono ?_
    have g : dist v (p.place (chord i)) = 1/2 + 2*p.γ :=
      (dist_comm ..).trans (chord_hub hp.tilt_nn _)
    rw [zero_add, g, dist_comm, inside_zero, inside_center i,
      dist_inside _ (by norm_num), sub_zero, bits_fin, bits_fin]
  have mid := (n.band.prod d.band).tp (Function.uncurry f.atMid)

  have hub_ := (mem.band.prod (u.band.prod (d.band_send _))).tp
    (fun a => f.atHub a.1 a.2.1 a.2.2)
  refine (((mid.mul hub_).mul (TP.prod fun i _ => end_ i)).contract).mono ?_
  unfold v
  rw [vertical, bits_fin, Fintype.sum_bool]
  linarith

/-- Convex mixtures of Kraft lengths. -/
lemma mix {I : Type} [Fintype I] (a b : I → ℝ)
    (ha : ∑ i, (2:ℝ)^(-a i) ≤ 1) (hb : ∑ i, (2:ℝ)^(-b i) ≤ 1)
    {w : ℝ} (hw : 0 ≤ w) :
    ∃ ℓ : I → ℝ, ∑ i, (2:ℝ)^(-ℓ i) ≤ 1 ∧ ∀ i, (1 + w) * ℓ i = a i + w * b i := by
  let x := 1 / (1+w)
  let y := w / (1+w)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have e : x+y = 1 := by unfold x y; field_simp
  refine ⟨fun i => a i*x + b i*y, ?_, fun i => by unfold x y; field_simp⟩
  calc
    _ ≤ ∑ i, (x * (2:ℝ)^(-a i) + y * (2:ℝ)^(-b i)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [neg_add, ← neg_mul, ← neg_mul,
        Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_mul (by norm_num : (0:ℝ)≤2),
        Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      exact Real.geom_mean_le_arith_mean2_weighted hx hy (by positivity) (by positivity) e
    _ ≤ 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_of_le_one_right hx ha)
        (mul_le_of_le_one_right hy hb)).trans_eq e

lemma volume_lengths (h : s.Bounds m) (l : s.Cells) :
    ∑ i, (2:ℝ) ^ (-(lg (p.C*s.N) - (lg (l.c i).n + lg (l.c i).r))) ≤ 1 := by
  have htot := mul_pos h.pValid.C_pos h.N_pos
  have eq i :
      (2:ℝ) ^ (-(lg (p.C*s.N) - (lg (l.c i).n + lg (l.c i).r))) =
      (l.c i).n * (l.c i).r / (p.C*s.N) := by
    rw [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), pow_lg htot,
      Real.rpow_add (by norm_num : (0:ℝ)<2), pow_lg (by exact_mod_cast (l.c i).n_pos),
      pow_lg (by exact_mod_cast (l.c i).r_pos)]
  simp_rw [eq]
  rw [← Finset.sum_div]
  exact (div_le_one htot).mpr l.volume

lemma count_lengths (hp : p.Valid) (l : s.Cells) :
    ∑ _ : Fin l.num, (2:ℝ)^(-lg (p.C*p.k^l.ν)) ≤ 1 := by
  have ht := mul_pos hp.C_pos (Real.rpow_pos_of_pos hp.k_pos l.ν)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ)≤2), pow_lg ht, ← div_eq_mul_inv]
  exact (div_le_one ht).mpr l.count

lemma Bounds.merged (h : s.Bounds m) (l : s.Cells) (f) :
    TP (merged s) (s.cells l f)
      (lg s.N + 2 * (p.b + 2*p.h - p.η) * p.G + 10 * lg p.C + 2) := by
  have hp := h.pValid
  obtain ⟨ℓ,hℓ,he⟩ := mix _ _ (volume_lengths h l) (count_lengths hp l) hp.tilt_nn
  refine tp_sum_length (merged_width hp s) ℓ hℓ (fun i => (merged_cell hp (f i)).mono ?_)
  rw [he i, lg, Real.logb_mul hp.C_pos.ne' h.N_pos.ne']
  have dpos : (1:ℝ) ≤ (l.c i).D := by exact_mod_cast (l.c i).D_pos
  linarith only [
    slope_cap hp l.ν, slope_le hp (by exact_mod_cast (l.c i).r_pos) (l.slant i),
    mul_le_mul_of_nonneg_right hp.ht_tilt (Real.logb_nonneg (by norm_num : (1:ℝ)<2) dpos),
    l.rise i, mul_le_mul_of_nonneg_right l.gap hp.G_pos.le,
    mul_le_mul_of_nonneg_right hp.slope hp.lg_C_nonneg, hp.lg_C_nonneg]

lemma Bounds.tp_cells (h : s.Bounds m) (l : s.Cells) (f) (t) :
    TP s.layout (s.close (s.cells l f) t) (s.benchmark - p.η*p.G - 500) := by
  have e i : dist (p.place hub) (p.place (rail i)) = 1/2 :=
    (dist_comm ..).trans (rail_hub i)
  apply (h.closing e (h.merged l f) t).mono
  unfold benchmark baseline
  linarith [h.pValid.room,h.pValid.lg_C_nonneg]

/-! ## Lifting terminal output

In the cell description use variables for the entries. Similarly for
the terms involving corrections, using the rank-factored expression.
At unit-circle evaluations they have the desired price and
entrywise bounds.
-/

open Dual.TorusInterpolation
open MvPolynomial

variable {R S K : Type}

section
variable [CommSemiring R] [CommSemiring S]

lemma map_close (φ : R →+* S) (v : s.Seam → R) (t : s.Stops R) :
    φ ∘ s.close v t = s.close (φ ∘ v) (tmap φ t) := by
  funext
  simp [close,tmap]

lemma map_output (φ : R →+* S) (g : s.Gates R) (t : s.Stops R) :
    φ ∘ s.output g t = s.output (gmap φ g) (tmap φ t) := by
  rw [output,map_close,output]
  congr 1
  funext
  simp [seam,gmap]

public lemma map_produce (φ : R →+* S) (z : s.Raw → R) :
    φ ∘ produce z = produce (φ ∘ z) := by
  funext e
  rw [Function.comp_apply, produce, produce, map_sum]
  exact Finset.sum_congr rfl fun _ _ => congrFun (map_output φ _ _) e

end

def Fill.map {c : Cell} (φ : R → S) (f : s.Fill c R) : s.Fill c S where
  atEnd i x y z := φ (f.atEnd i x y z)
  atMid x y := φ (f.atMid x y)
  atHub x y z := φ (f.atHub x y z)

lemma map_cells [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (l : s.Cells) (f : ∀ i, s.Fill (l.c i) R) :
    φ ∘ s.cells l f = s.cells l (fun i => (f i).map φ) := by
  funext
  simp [cells, cell, Fill.map]

variable [Field K]

@[expose] public def Lift (U : s.Entry → K) (B q : ℝ) : Prop :=
  ∃ u : s.Entry → Poly K, specialize K ∘ u = U ∧
    ∀ φ : Poly K →+* ℂ, Torus φ →
      (∀ x, ‖(φ ∘ u) x‖ ≤ B) ∧ TP s.layout (φ ∘ u) q

lemma Lift.mono {U : s.Entry → K} {B B' q q' : ℝ} (hu : Lift U B q)
    (hb : B ≤ B') (hq : q ≤ q') : Lift U B' q' := by
  obtain ⟨u, eu, h⟩ := hu
  exact ⟨u, eu, fun φ hφ => ⟨fun x => ((h φ hφ).1 x).trans hb, (h φ hφ).2.mono hq⟩⟩

lemma Lift.add {U V : s.Entry → K} {B C q q' : ℝ} (hu : Lift U B q) (hv : Lift V C q')
    (h : s.Bounds m) : Lift (U+V) (B+C) (max q q' + 100) := by
  obtain ⟨u,rfl,tu⟩ := hu
  obtain ⟨v,rfl,tv⟩ := hv
  refine ⟨u+v, funext fun _ => map_add .., fun φ hφ => ?_⟩
  obtain ⟨bu,pu⟩ := tu φ hφ
  obtain ⟨bv,pv⟩ := tv φ hφ
  rw [show φ ∘ (u+v) = φ ∘ u + φ ∘ v from funext fun _ => map_add ..]
  exact ⟨fun x => (norm_add_le ..).trans (add_le_add (bu x) (bv x)),
    pu.add pv h.width⟩

lemma spec_id : specialize K ∘ X = id := funext specialize_X

lemma Bounds.norm_close (h : s.Bounds m)
    (v : s.Seam → ℂ) (hv : ∀ x, ‖v x‖ ≤ p.D m ^ 5)
    (t : s.Stops ℂ) (ht : ∀ x i j, ‖t x i j‖ = 1) (x : s.Entry) :
    ‖s.close v t x‖ ≤ p.D m ^ 13 := by
  calc
    _ ≤ ∑ _ : s.Route, p.D m ^ 5 := by
      unfold close
      refine norm_sum_le_of_le _ (fun r _ => ?_)
      rw [norm_mul,norm_prod]
      simp_rw [ht, Finset.prod_const_one, mul_one]
      exact hv _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show (13:ℕ)=8+5 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_right h.route (pow_nonneg h.D_nonneg _)

lemma Bounds.lift_terminal (h : s.Bounds m) (g : s.Gates K) (t : s.Stops K)
    (hg : s.Terminal g) :
    Lift (s.output g t) (p.D m ^ 13) (s.benchmark - p.η*p.G - 500) := by
  obtain ⟨l,f,e⟩ := hg
  let u : s.Entry → Poly K := s.close (s.cells l fun i => (f i).map X) (tmap X t)
  have eq {S : Type} [CommSemiring S] (φ : Poly K →+* S) :
      φ ∘ u = s.close (s.cells l fun i => (f i).map (φ ∘ X)) (tmap (φ ∘ X) t) := by
    dsimp only [u]
    rw [map_close, map_cells]
    rfl
  refine ⟨u, ?_, fun φ hφ => ?_⟩
  · rw [eq, spec_id, output, e]; rfl

  · rw [eq]
    refine ⟨h.norm_close _ (fun x => ?_) _ (fun _ _ _ => hφ _), h.tp_cells _ _ _⟩
    unfold cells
    apply le_trans _ (h.cell_expansion l)
    refine norm_sum_le_of_le _ fun i _ => ?_
    unfold cell
    refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
    · intro _ _
      simp only [norm_mul, norm_prod, Fill.map, Function.comp_apply, hφ _, one_mul,
        Finset.prod_const_one, le_refl]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma Bounds.norm_seam (h : s.Bounds m) (g : s.Gates ℂ)
    (hg : ∀ i a b, ‖g i a b‖ ≤ p.D m ^ 2) (x : s.Seam) :
    ‖s.seam g x‖ ≤ p.D m ^ 5 := by
  calc
    _ ≤ ∑ _ : s.Mid, p.D m ^ 2 * p.D m ^ 2 := by
      unfold seam
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [Fintype.prod_bool, norm_mul]
      exact mul_le_mul (hg ..) (hg ..) (norm_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← pow_add,
        show (5:ℕ)=2+2+1 from rfl, pow_succ' _ (2+2)]
      exact mul_le_mul_of_nonneg_right h.mid (pow_nonneg h.D_nonneg _)

set_option backward.isDefEq.respectTransparency false in
omit [Field K] in
lemma Factor.norm (i) (F : s.Factor i K) {φ : Poly K →+* ℂ} (hφ : Torus φ) (a b) :
    ‖(F.map (φ ∘ X)).val a b‖ ≤ F.k := by
  rw [val, Matrix.mul_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
  · intro _ _
    rw [norm_mul]
    simp only [map, Matrix.map_apply, Function.comp_apply, hφ _, one_mul, le_refl]
  · simp; exact le_rfl

lemma Bounds.lift_low (h : s.Bounds m) (g : s.Gates K) (t : s.Stops K) {i}
    (hr : (g i).rank ≤ p.s * (s.N*s.M)) :
    Lift (s.output g t) (p.D m ^ 13) (s.benchmark - p.η*p.G - 500) := by
  choose F e k using fun j => Factor.of_rank (g j)
  let u : s.Entry → Poly K :=
    s.output (error fun j => (F j).map X) (tmap X t)
  have eq {S : Type} [CommSemiring S] (φ : Poly K →+* S) :
      φ ∘ u = s.output (error fun j => (F j).map (φ ∘ X)) (tmap (φ ∘ X) t) := by
    dsimp only [u]
    rw [map_output, gmap_error]
    rfl
  refine ⟨u, ?_, fun φ hφ => ?_⟩
  · rw [eq, spec_id]
    congr 1
    exact funext e
  · rw [eq]
    refine ⟨h.norm_close _ (h.norm_seam _ ?_) _ (fun _ _ _ => hφ _),
      h.tp_low (i := i) _ _ ?_⟩
    · intro j a b
      apply (Factor.norm j _ hφ a b).trans
      rw [k]
      exact le_trans (Nat.cast_le.mpr (Matrix.rank_le_card_height _)) (h.row j)
    · rw [← k] at hr
      exact le_trans (Nat.cast_le.mpr (Factor.rank _)) hr

def sides (x y : s.Gates K) : s.Gates K
  | false => x false
  | true => y true

lemma expand (g c : s.Gates K) (t : s.Stops K) :
    s.output (g+c) t =
      s.output g t + s.output (sides g c) t + s.output (sides c (g+c)) t := by
  funext
  simp only [Pi.add_apply, output, close, seam, Fintype.prod_bool, Matrix.add_apply, sides,
    add_mul, mul_add, Finset.sum_add_distrib]

lemma Bounds.lift_copy (h : s.Bounds m)
    (g c : s.Gates K) (t : s.Stops K) (hg : s.Terminal g) (hc : s.Cost p.s c) :
    Lift (s.output (g+c) t) (3*p.D m ^ 13) (s.benchmark - p.η*p.G - 300) := by
  rw [expand]
  refine (((h.lift_terminal g t hg).add
    (h.lift_low (sides g c) t (i := true) (hc true)) h).add
    (h.lift_low (sides c (g+c)) t (i := false) (hc false)) h).mono (by linarith) ?_
  rw [max_self, max_eq_left (by linarith)]
  linarith

public lemma Bounds.lift_produce (h : s.Bounds m)
    (g c : Bool → s.Gates K) (t : Bool → s.Stops K)
    (hg : ∀ j, s.Terminal (g j)) (hc : ∀ j, s.Cost p.s (c j)) :
    Lift (produce (pack (fun j => g j + c j) t))
      (p.D m ^ 14) (s.benchmark - p.η*p.G) := by
  have eq : produce (pack (fun j => g j + c j) t) =
      s.output (g true + c true) (t true) + s.output (g false + c false) (t false) := by
    funext
    rw [produce_pack, Fintype.sum_bool]
    rfl
  rw [eq]
  have one j := h.lift_copy (g j) (c j) (t j) (hg j) (hc j)
  refine ((one true).add (one false) h).mono ?_ ?_
  · rw [← add_mul, pow_succ' _ 13]
    exact mul_le_mul_of_nonneg_right (by linarith [h.D_large]) (pow_nonneg h.D_nonneg _)
  · rw [max_self]; linarith

end Shape
end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
