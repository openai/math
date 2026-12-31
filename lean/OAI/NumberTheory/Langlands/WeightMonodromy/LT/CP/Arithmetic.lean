module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Step
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.NoSample
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Towline.Fast.Claim
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Desk

/-!
# Sampled height

Combines geometry, recurrence, and normalization.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

open ArithmeticGeometry.Langlands Langlands Langlands.GaloisReciprocity

open _root_.Filter Real _root_.NumberField WeilHeightFacts Incidence.Packets.Height

variable {p : ℕ} [Fact p.Prime] {f : AbsGal ℚ → QpBar p}
variable {σ : AlgClosure ℚ →+* QpBar p} {E : LField}

private def Receipt (f : AbsGal ℚ → QpBar p) :=
  ∃ C ≥ (0:ℝ), ∃ S : Set (FinPlace ℚ),
    (∀ v ∈ S, AllNormLe (f v.aFrob) ((v.q : ℝ) ^ C) ∧
      weilHeight (f v.aFrob) ≤ C * log v.q) ∧
    ∃ A > 0, ∀ R : ℝ, ∀ᶠ t in atTop, missingMass S t R ≤ exp (-A*t)

private theorem log_big :
    Tendsto (fun v : FinPlace ℚ => log v.q) cofinite atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite)

variable [WeilHeightFacts]

private theorem claim (w : FinPlace ℚ → ℝ) (tight : TightHeight w)
    (g : ℝ) (top : ∀ᶠ v : FinPlace ℚ in cofinite, ∃ x : E,
      f v.aFrob = σ (E.emb x) ∧ IsIntegral ℤ x ∧ house x ≤ g*w v)
    (gp : 0 ≤ g) :
    Receipt f := by
  obtain ⟨C, hC, s, fee, A, hA, small⟩ := tight
  let t := {v : FinPlace ℚ | AllNormLe (f v.aFrob) ((v.q:ℝ)^(C+1)) ∧
    weilHeight (f v.aFrob) ≤ (C+1)*log v.q}
  refine ⟨C+1, by positivity, t, fun _ hv => hv, A,hA,fun R => ?_⟩
  have sub : ∀ᶠ v in cofinite, v ∈ s → v ∈ t := by
    filter_upwards [top, log_big.eventually (eventually_ge_atTop g)] with v hv big in_s
    obtain ⟨x, eq, ix, bound⟩ := hv
    have hx : house x ≤ exp ((C+1)*log v.q) := by
      rw [add_mul, one_mul, add_comm, exp_add]
      exact bound.trans ((mul_le_mul_of_nonneg_left (fee v in_s) gp).trans
        (mul_le_mul_of_nonneg_right (big.trans (by linarith [add_one_le_exp (log v.q)])) (exp_pos _).le))
    refine ⟨?_, ?_⟩
    · have vp : (0 : ℝ) < v.q := by exact_mod_cast v.one_lt_q.trans' Nat.one_pos
      rw [eq, rpow_def_of_pos vp, mul_comm]
      exact ((allNormLe_iff.mpr fun _ => (norm_embedding_le_house ..).trans hx).map _).map _
    · rw [eq, weilHeight_map, weilHeight_map]
      exact (weilHeight_le_house ix).trans ((log_le_iff_le_exp
        (zero_lt_one.trans_le (le_max_left ..))).mpr (max_le
          (one_le_exp_iff.mpr (mul_nonneg (by positivity) (gp.trans big))) hx))
  filter_upwards [eventually_missingMass_le sub.degreeOne R, small R] with _ a b using a.trans b

/-- Rows-level interface connecting to arithmetic. -/
private def Uniform :=
  ∀ {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (c : Codec E K) (R : Rows (AbsGal ℚ) K) (_ : R.rep.FinitelyRamified)
    (bad : Set (FinPlace ℚ)), bad.Finite →
    ∀ {w D}, House c R bad w → 0 < D → Envelope w D → TightHeight w

private theorem via_desk (uniform : Uniform) (d : Desk f σ E) (hf : FrobeniusFunction f)
    (C : ℝ) (top : ∀ᶠ v : FinPlace ℚ in cofinite, (∃ x : E, f v.aFrob = σ (E.emb x)) ∧
      IsIntegral ℤ (f v.aFrob) ∧ weilHeight (f v.aFrob) ≤ log v.q ^ C) :
    Receipt f := by
  obtain ⟨k, desk⟩ := d.poly C
  have values : ∀ᶠ v : FinPlace ℚ in cofinite, ∃ x : E,
      f v.aFrob = σ (E.emb x) ∧ IsIntegral ℤ x ∧ IsIntegral ℤ (d.γ*x) ∧
      house (d.γ*x) ≤ exp (log v.q ^ k / 2) := by
    filter_upwards [top, log_big.eventually desk] with v good quote
    obtain ⟨⟨x, eq⟩, ix, b⟩ := good
    exact ⟨x, eq, (isIntegral_algHom_iff (σ.comp E.emb).toIntAlgHom (σ.comp E.emb).injective).mp
      (eq ▸ ix), by simpa using d.preserve eq 1 (by simpa), (quote _ x eq b).1⟩
  obtain ⟨s, hs, good⟩ := eventually_iff_exists_mem.mp values
  choose! x eq int scaled size using good
  let w (v : FinPlace ℚ) := min (house (d.γ*x v)) (exp (log v.q ^ k / 2))
  have bound v hv : w v = house (d.γ*x v) := min_eq_left (size v hv)
  have houseW : House d.c d.R sᶜ w := by
    intro p hp
    rw [Set.notMem_compl_iff] at hp
    exact ⟨⟨_, scaled p hp⟩, d.local_eq (eq p hp), (bound p hp).symm⟩
  have env : Envelope w (2*k+1) := by
    filter_upwards [eventually_ge_atTop 2] with t ht v hv
    have low : 0 ≤ log v.q := log_nonneg (by exact_mod_cast v.one_lt_q.le)
    refine (min_le_right ..).trans (exp_le_exp.mpr ?_)
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by linarith)
      (le_add_of_nonneg_right zero_le_one))
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), rpow_natCast_mul (by positivity), rpow_natCast]
    exact (div_le_self (by positivity) (by norm_num)).trans
      (pow_le_pow_left₀ low (hv.trans (by nlinarith)) _)
  refine claim (σ := σ) (E := E) w (uniform d.c d.R (d.finite hf) _ hs houseW
    (by positivity) env) (house d.γ⁻¹) ?_ (house_nonneg _)
  filter_upwards [hs] with v hv
  exact ⟨x v, eq v hv, int v hv, by rw [bound v hv]; simpa [d.nz] using house_mul_le d.γ⁻¹ (d.γ*x v)⟩

private theorem via_uniform (uniform : Uniform) (hf : FrobeniusFunction f) (poly : PolyHeight f)
    (integral : ∀ᶠ v : FinPlace ℚ in cofinite, IsIntegral ℤ (f v.aFrob)) : Receipt f := by
  by_cases nz : f = 0
  · subst f
    refine ⟨0, le_rfl, Set.univ, fun v _ => ?_, 1,zero_lt_one,fun R => ?_⟩
    · rw [Pi.zero_apply, rpow_zero, weilHeight_zero, zero_mul]
      have h : AllNormLe (0 : ℚ) 1 := allNormLe_iff.mpr (by simp)
      exact ⟨by simpa using h.map (algebraMap ℚ (QpBar p)), le_rfl⟩
    · filter_upwards [eventually_missingMass_zero (F := ℚ) univ_mem R, eventually_gt_atTop 0] with t h ht
      rw [h]
      positivity
  obtain ⟨σ, F, hF, C, bill⟩ := poly
  let E₀ : LField := ⟨F, hF⟩
  obtain ⟨E, ⟨d⟩, le⟩ := ((eventually_desk σ hf nz).and (eventually_ge_atTop E₀)).exists
  refine via_desk uniform d hf C ?_
  filter_upwards [bill, integral] with v hv int
  obtain ⟨⟨x, hx, eq⟩, budget⟩ := hv
  obtain ⟨y, rfl⟩ := LField.mem_subfield.mp (LField.subfield_le.mpr le hx)
  exact ⟨⟨y, eq⟩, int, budget⟩


private theorem both (uniform : Uniform) : Height ∧ Towline.Fast := by
  constructor
  · intro p _ f hf poly int
    obtain ⟨C,hC,S,b,A,hA,small⟩ := via_uniform uniform hf poly int
    refine ⟨C,hC,S,b,fun R _ N => ?_⟩
    have g := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero N A hA
    filter_upwards [small R, g.eventually (ge_mem_nhds zero_lt_one),
      eventually_gt_atTop 0] with t b a tp
    rw [rpow_neg tp.le, inv_eq_one_div]
    exact b.trans ((le_div_iff₀' (by positivity)).mpr a)
  · intro p _ f hf poly int
    obtain ⟨C,_,S,b,A,hA,small⟩ := via_uniform uniform hf poly int
    refine ⟨C,A,hA,?_⟩
    filter_upwards [small 1] with t bt
    exact (missingMass_anti (fun v hv => (b v hv).2) t 1).trans bt

public theorem height_of [Panel.BookAPI] [Panel.EvalAPI]
    (pad : SparsePadding.{0}) (cross : ∃ J, 0 ≤ J ∧ Tile.Cross.{0} J)
    (frames : ∀ {E K : Type} [Field E] [NumberField E]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (c : Codec E K) (R : Rows (AbsGal ℚ) K) k, ∃ f, FramesRule c R k f)
    (pkt : PacketTheorem) (towers : Towers)
    (sweep : ∀ {E K : Type} [Field E] [NumberField E]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (c : Codec E K) (R : Rows (AbsGal ℚ) K) {b : Set (FinPlace ℚ)} (_ : Tower R b),
      b.Finite → ∀ {w}, House c R b w → Sweep w) :
    Height ∧ Towline.Fast := by
  apply both
  intro E K _ _ _ _ _ c R fin s small w D h hD env
  obtain ⟨b, sub, finite, ⟨tower⟩⟩ := towers R fin s small
  have home : House c R b w := fun p hp => h p fun e => hp (sub e)
  exact tight env hD (no_sample tower pad cross (frames c R) pkt finite home)
    (sweep c R tower finite home)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
