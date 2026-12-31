module

public import OAI.NumberTheory.Langlands.LMS.TitsAPI
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.Geometry.Langlands.BTDilations

/-!
# Rays and positive integer times
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory _root_.Filter

open Topology

noncomputable section

namespace RaysAgg

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} (T : S.TitsSystem)
  {A B : Row C}

@[expose] def τ (n : ℕ) : ℝ := n + 1

lemma τ_pos (n : ℕ) : 0 < τ n := by unfold τ; positivity

lemma τ_mono : Monotone τ := fun _ _ h => by unfold τ; gcongr

lemma τ_tendsto : Tendsto τ atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

@[expose] def travel (x : T.space A) (t : ℝ) : S A :=
  T.solar (dilate t x)

@[expose] def Compatible (p : ℕ → S A) : Prop :=
  ∀ n m, n ≤ m → p n = interp 0 (p m) (τ n / τ m)

lemma travel_interp (x : T.space A) {s : ℝ} {m : ℕ} (h : s ≤ τ m) :
    travel T x s = interp 0 (travel T x (τ m)) (s / τ m) := by
  simp only [travel, T.eval]
  rcases le_total 0 s with hs | hs
  · exact ((T.iso x).interp_ray_div _ hs h).symm
  · rw [Tits.ray_nonpos _ _ hs, interp_of_nonpos]
    exact div_nonpos_of_nonpos_of_nonneg hs (τ_pos _).le

lemma compatible (x : T.space A) : Compatible (fun n => travel T x (τ n)) :=
  fun _ _ h => travel_interp T x (τ_mono h)

lemma realize {p : ℕ → S A} (hp : Compatible p) :
    ∃ x : T.space A, ∀ n, travel T x (τ n) = p n := by
  have H (s : ℝ) : ∃ z, ∀ᶠ m in atTop,
      s ≤ τ m ∧ z = interp 0 (p m) (s / τ m) := by
    rcases le_total s 0 with hs | hs
    · refine ⟨0, Eventually.of_forall fun m => ⟨hs.trans (τ_pos _).le, ?_⟩⟩
      rw [interp_of_nonpos _ _ (div_nonpos_of_nonpos_of_nonneg hs (τ_pos _).le)]
    obtain ⟨n, hn⟩ := (τ_tendsto.eventually (eventually_ge_atTop s)).exists
    refine ⟨interp 0 (p n) (s / τ n), ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    have d := τ_mono hm
    refine ⟨hn.trans d, ?_⟩
    rw [hp n m hm, interp_interp_left _ _ (div_nonneg (τ_pos n).le (τ_pos m).le)
      ((div_le_one (τ_pos m)).mpr d) (div_nonneg hs (τ_pos n).le)
      ((div_le_one (τ_pos n)).mpr hn),
      div_mul_div_cancel₀ (τ_pos n).ne']
  choose f hf using H
  have z : f 0 = 0 := by
    obtain ⟨m, -, h⟩ := (hf 0).exists
    simpa using h
  have hg : IsGeoRay f := by
    intro s t hs ht
    obtain ⟨m, ⟨as', es⟩, ⟨at', et⟩, a, e⟩ := ((hf s).and ((hf t).and (hf 1))).exists
    have p := τ_pos m
    rw [es, et, dist_interp_interp _ _ (div_nonneg hs p.le) ((div_le_one p).mpr as')
      (div_nonneg ht p.le) ((div_le_one p).mpr at'), e, z,
      dist_interp_left _ _ (div_nonneg zero_le_one p.le) ((div_le_one p).mpr a),
      ← sub_div, abs_div, abs_of_pos p]
    ring
  refine ⟨T.iso.symm (titsEnd f), fun n => ?_⟩
  obtain ⟨m, ⟨-, h⟩, hm⟩ := ((hf (τ n)).and (eventually_ge_atTop n)).exists
  have q := hg.titsEnd_ray (τ_pos n).le
  rw [z] at q
  rw [travel, T.eval, IsometryEquiv.apply_symm_apply, q, h]
  exact (hp n m hm).symm

lemma travel_norm (x : T.space A) (n : ℕ) :
    dist (travel T x (τ n)) 0 = τ n * dist x 0 := by
  rw [travel, T.solar.dist_zero, dist_dilate_zero _ (τ_pos n).le]

lemma tendsto_dist (x y : T.space A) :
    Tendsto (fun n => dist (travel T x (τ n)) (travel T y (τ n)) / τ n)
      atTop (𝓝 (dist x y)) := by
  simp only [travel, T.eval]
  have H := Tits.tendsto_ratio (T.iso x) (T.iso y) 0 0
  rw [T.iso.dist_eq] at H
  exact H.comp τ_tendsto

lemma tendsto_charge (x : T.space A) (y : S A) :
    Tendsto (fun n => pairing (travel T x (τ n)) y / τ n)
      atTop (𝓝 (T.solar.J x y)) := by
  have H : Tendsto (fun t => (t ^ 2 * dist x 0 ^ 2 - dist (travel T x t) y ^ 2) / (2 * t))
      atTop (𝓝 (-(T.iso x).busemann 0 y)) := by
    refine ((T.iso x).tendsto_Q 0 y).neg.congr fun t => ?_
    have D : dist (T.iso x) 0 = dist x 0 := by simpa only [T.iso_zero] using T.iso.dist_eq x 0
    simp only [Tits.Q, D, travel, T.eval, dist_comm y]
    ring
  have D : T.solar.J x y = -(T.iso x).busemann 0 y := H.limUnder_eq
  rw [D, ← add_zero (-(T.iso x).busemann 0 y)]
  have R := (tendsto_const_nhds (x := dist y 0 ^ 2 / 2)).div_atTop τ_tendsto
  refine ((H.comp τ_tendsto).add R).congr fun n => ?_
  simp only [Function.comp_apply, pairing, travel_norm]
  ring

lemma travel_zero (A) (n : ℕ) :
    travel T (0 : T.space A) (τ n) = 0 := by
  rw [← dist_eq_zero, travel_norm, dist_self, mul_zero]

lemma travel_shift (x : T.space A) (r : ℝ) (n : ℕ) :
    travel T (shift x r) (τ n) = shift (travel T x (τ n)) (τ n * r) := by
  simp only [travel, dilate_shift _ (τ_pos n).le, T.solar.map_shift]

lemma travel_act (e : A.Iso B) (x : T.space A) (n : ℕ) :
    travel T (T.space.act e x) (τ n) = S.act e (travel T x (τ n)) := by
  simp only [travel, ← T.space.act_dilate, T.solar.map_act]

lemma travel_sum (h : A.Same B) (x : T.space A) (y : T.space B) (n : ℕ) :
    travel T (T.space.sum h x y) (τ n) =
    S.sum h (travel T x (τ n)) (travel T y (τ n)) := by
  simp only [travel, ← T.space.sum_dilate, T.solar.map_sum]

lemma travel_mul (x : T.space A) (y : T.space B) (n : ℕ) :
    travel T (T.space.mul x y) (τ n) =
    S.mul (travel T x (τ n)) (travel T y (τ n)) := by
  simp only [travel, ← T.space.mul_dilate, T.solar.map_mul]

end RaysAgg
end

end OAI.NumberTheory.Langlands.LMS
