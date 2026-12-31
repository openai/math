module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet.CastWet
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FeeGlass.FeeGlassPi
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.Fr.Deep
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Sector denominators

A sheet fits both views of `Reads` through a test duration.
* columns: vectors in span at that depth, accurate modulo any slightly
  shallower bracket (the lifted column does this too);
* digits: the same span read on the relative rational window.
The kernel of reading digits is contained in that span precisely for
the reason needed here: the bottom rational frame lies below the span.

We also transport brushes through the frame view. Each feeding edge lifts
via the ordinary digit chart of the rational windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet

open ArithmeticGeometry.Langlands

open Matrix Digit Period Real

variable {ρ : Type} {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable (X : Sheet p ι)

abbrev frameCol := Fr.cols (Fr.rat X.g).val
abbrev digitCol := Fr.dp X.g X.b
abbrev digitPath := Fr.path X.g X.b X.T.M
abbrev digitRate := Fr.rate X.g X.T.M

lemma deep_le_sink {d : ℝ} {q : ℚ} (hq : (q:ℝ)*logP p < d) :
    Fr.deep p ι d ⊓ X.U ≤ sink q X.U := by
  rcases le_total q 0 with hn|hn
  · exact inf_le_right.trans ((sink_zero X.U).symm.le.trans (sink_anti hn X.U))
  rintro _ ⟨hx, y, rfl⟩
  have hd := (Fr.cols_deep ..).mp hx
  have dv (i) : boxBracket p q ∣ y i := by
    -- dvd argument as in Fr.Long.
    have hi : y i ∈ Witt.bracket p (Tilt p (Cp p)) q :=
      Witt.bracket_anti ((lt_div_iff₀ (logP_pos _)).mpr hq).le (hd i)
    have e : ‖(boxTilt p q).val‖ = pRad p q := by rw [boxTilt_val p hn, Tilt.norm_scale]
    rw [boxBracket_eq]
    rw [Witt.mem_bracket_iff_dvd_of_scaled (boxTilt p q) e] at hi
    · exact hi
    · have hp : (boxTilt p q).val ≠ 0 := norm_pos_iff.mp (by rw [e]; exact pRad_pos _ _)
      exact ⟨_, mul_inv_cancel₀ hp, by rw [Depth, norm_inv, e, pRad_neg]⟩
  choose z hz using dv
  refine mem_sink.mpr ⟨_, ⟨z,rfl⟩, ?_⟩
  rw [← map_smul]
  exact congrArg _ (funext fun i => (hz i).symm)

variable {X} {s D : ℝ} {T₀ : Traj p ι}

lemma Valid.reads [Fr.ShapeAPI p] (h : X.Valid s D T₀)
    {u : ℝ} (hu : u ∈ slit p) {q : ℚ} (hq : (q:ℝ)*logP p < D * exp (-u)) :
    FeeGlass.Reads X.frameCol X.digitCol q X.U (X.col u) (std p _) (X.digitPath D u) where
  range_col := rfl
  range_digit := by
    rw [digitCol, Fr.dp, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (Fr.present_surj X.g X.b), Submodule.map_top]
    rfl
  ker := by
    rw [digitCol, Fr.ker_dp h.bounds.le]
    intro x hx
    rw [LinearMap.mem_ker, frameCol] at hx
    rw [Submodule.mem_comap, hx]
    exact Submodule.zero_mem _
  overlap := by
    let d := D * exp (-u)
    refine ⟨(Fr.span d (X.T.M u)).comap X.frameCol, ?_, ?_, rfl⟩
    · rw [digitCol, Fr.ker_dp h.bounds.le]
      apply Submodule.comap_mono
      exact le_sup_left.trans ((h.bounds.lower u hu).span)
    · rw [Submodule.map_comap_eq, ← h.lift u hu]
      change Play.Same _ _ (X.U ⊓ _)
      apply Play.Same.of_le
      · exact le_sup_of_le_left (le_inf (h.col_le u hu) le_sup_left)
      · rintro x ⟨hx,hx'⟩
        obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx'
        exact Submodule.mem_sup.mpr ⟨_,hy,z, X.deep_le_sink hq ⟨hz, (X.U.add_mem_iff_right
          (h.col_le u hu hy)).mp hx⟩,rfl⟩

lemma inj_frameCol (X : Sheet p ι) : Function.Injective X.frameCol := by
  exact Fr.cols_inj _

local notation "A" => AinfC p
local notation "C" => (ι → A)

variable {X Y : Sheet p ι} {a : ℚ}

lemma Feeds.frame_lift (h : X.Feeds Y a) :
    ∃ k : C →ₗ[A] C,
      (∀ x, Y.frameCol (k x) = a • X.frameCol x) ∧
      (∀ x, Y.digitCol (k x) = DA.loc p h.digit (X.digitCol x)) := by
  let e := Pi.basisFun A ι
  have gen (i) :
      ∃ y : C, Y.frameCol y = a • X.frameCol (e i) ∧
        Y.digitCol y = DA.loc p h.digit (X.digitCol (e i)) := by
    rw [show e i = Pi.single i 1 by simp [e]]
    let x := Fr.ratCol X.g i
    have hx : X.frameCol (Pi.single i 1) = algebraMap _ (FrameC p) ∘ x.val := by
      -- cf. cols_incl in Fr.Present.
      rw [frameCol, Fr.cols_single]
      change _ = _ ∘ lin X.g (Pi.single i 1)
      rw [lin_apply]
      simp only [Matrix.mulVec_single_one]
      rfl
    let x' : lat Y.g := ⟨a • x.val, h.g _ x.property⟩
    obtain ⟨y, hy, hp⟩ := Fr.chart Y.g Y.b x'
    refine ⟨y, ?_, ?_⟩
    · rw [hx, frameCol, hy]
      funext j
      exact map_rat_smul _ _ _
    · change inc _ _ (Fr.present Y.g Y.b y) =
        DA.loc p h.digit (inc _ _ (Fr.present X.g X.b (Pi.single i 1)))
      rw [hp, Fr.present_single, DA.loc, locMap_inc, DA.map_ι,
        h.digit_on (x := x) (y := x') rfl]
  choose y col dig using gen
  let k := e.constr A y
  have key i : k (e i) = y i := e.constr_basis ..
  refine ⟨k, ?_, ?_⟩
  · have E : Y.frameCol ∘ₗ k = a • X.frameCol := by
      apply e.ext
      intro i
      rw [LinearMap.comp_apply, key, col]
      rfl
    exact fun x => DFunLike.congr_fun E x
  · have E : Y.digitCol ∘ₗ k = DA.loc p h.digit ∘ₗ X.digitCol := by
      apply e.ext
      intro i
      rw [LinearMap.comp_apply, key, dig]
      rfl
    exact fun x => DFunLike.congr_fun E x

variable [Fintype ρ] {v : ρ → Sheet p ι} {l : ρ → ℕ} {B : Matrix ρ ρ ℚ}

abbrev frameJoint (v : ρ → Sheet p ι) := FeeGlass.joint fun i => (v i).frameCol

lemma Wet.frame_lift (h : Wet v l B) :
    ∃ e : (ρ → C) ≃ₗ[A] (ρ → C),
      (∀ x, frameJoint v (e x) = rows A B (frameJoint v x)) ∧
      (∀ x i, (v i).digitCol (e x i) =
        ∑ j, DA.loc p (h.feeds i j).digit ((v j).digitCol (x j))) := by
  choose k col dig using fun i j => (h.feeds i j).frame_lift
  let e := h.toCastFlow.cast (X := fun _ => C)
    (fun i j => (k i j).toAddMonoidHom)
    (by
      intro i x hii
      apply (v i).inj_frameCol
      change (v i).frameCol (k i i x) = _
      rw [col, hii, one_smul])
    (by
      intro i j x hij
      apply (v i).inj_frameCol
      change (v i).frameCol (k i j x) = _
      rw [col, hij, zero_smul, map_zero])
  have he x i : e x i = ∑ j, k i j (x j) := rfl
  have he' (r : A) x : e (r • x) = r • e x := by
    funext i
    simp only [Pi.smul_apply, he, map_smul, Finset.smul_sum]
  refine ⟨{e with map_smul' := he'}, ?_, ?_⟩
  · intro x
    funext i
    change (v i).frameCol (e x i) = _
    rw [he, map_sum, rows_apply]
    exact Finset.sum_congr rfl fun j _ => col i j (x j)
  · intro x i
    change (v i).digitCol (e x i) = _
    rw [he, map_sum]
    exact Finset.sum_congr rfl fun j _ => dig i j (x j)

open MeasureTheory

lemma Valid.integrable_index (h : X.Valid s D T₀) : IntegrableOn X.index (slit p) :=
  (Fr.integrable_deg h.bounds.step).sub (integrableOn_const measure_Ioc_lt_top.ne)

lemma Valid.integral_index (h : X.Valid s D T₀) :
    ∫ u in slit p, X.index u = X.digitRate := by
  have hc : IntegrableOn (fun _ => (Fr.deg (Fr.rat X.g) : ℝ)) (slit p) :=
    integrableOn_const measure_Ioc_lt_top.ne
  unfold index
  rw [integral_sub (Fr.integrable_deg h.bounds.step) hc,
    digitRate, Fr.rate, ← Fr.height_const (Fr.rat X.g)]
  rfl

omit [Fintype ρ] in
lemma plate_depth (p : ℕ) [Fact p.Prime] {T D : ℝ} (hD : T < D)
    {z : ρ → ℝ} (hz : ∀ i, z i ≤ T) (u : ℝ) :
    ∃ q : ℚ, q * logP p < D * exp (-u) ∧ ∀ i, z i / exp u ≤ q * logP p := by
  have hp := logP_pos p
  obtain ⟨q, lo, hi⟩ := exists_rat_btwn <|
    (div_lt_div_iff_of_pos_right hp).mpr
      (mul_lt_mul_of_pos_right hD (exp_pos (-u)))
  refine ⟨q, (lt_div_iff₀ hp).mp hi, fun i => ?_⟩
  rw [div_eq_mul_inv, ← exp_neg]
  exact (mul_le_mul_of_nonneg_right (hz i) (exp_pos _).le).trans ((div_lt_iff₀ hp).mp lo).le

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet
