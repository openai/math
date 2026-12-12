module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFGalois

/-!
# Evaluation on the annulus

At π the tilt of p, [π]/p differs from 1 by an element nilpotent at
jet length n. All integer powers therefore have norm ≤ p^n at this jet
length. Consequently [a] has norm there ≤ p^{n+1}|a|. This estimate
on monomials suffices by digit expansions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p


open IsUltrametricDist

/-! ## Toolbox -/

variable (p) in
lemma extend {S X Y : Type*} [Ring S]
    [NormedRing X] [NormedAlgebra ℚ_[p] X]
    [NormedRing Y] [NormedAlgebra ℚ_[p] Y] [CompleteSpace Y]
    (i : S →+* X) (hd : DenseRange i)
    (j : S →+* Y) (C : ℝ) (h : ∀ a, ‖j a‖ ≤ C * ‖i a‖) :
    ∃ φ : X →ₐ[ℚ_[p]] Y, Continuous φ ∧ ∀ a, φ (i a) = j a := by
  let := PseudoMetricSpace.induced i inferInstance
  have hi := (show Isometry i from fun _ _ => rfl).isUniformInducing
  have hj : UniformContinuous j := by
    refine (LipschitzWith.of_dist_le_mul («K»:=C.toNNReal) ?_).uniformContinuous
    intro a b
    change dist _ _ ≤ _ * dist (i a) (i b)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact (h _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  let φ := IsDenseInducing.extendRingHom hi hd hj
  have he : ∀ a, φ (i a) = j a :=
    (hi.isDenseInducing hd).extend_eq hj.continuous
  have hc : Continuous φ := (uniformContinuous_uniformly_extend hi hd hj).continuous
  exact ⟨{ φ with commutes' := qp_comm p φ hc },hc,he⟩

lemma expand_limit {Y : Type*} [NormedRing Y] [NormedAlgebra ℚ_[p] Y] (f : B →+* Y)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (p : Y)^i * f (Ainf.teich (digit i x)))
      atTop (𝓝 (f x)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p])) Padic.norm_p_lt_one))
  intro n
  rw [dist_comm,dist_eq_norm]
  conv_lhs => arg 1; lhs; rw [expand x n,map_add,map_sum]
  simp only [map_mul,map_pow,map_natCast,add_sub_cancel_left]
  rw [← map_natCast (algebraMap ℚ_[p] Y), ← map_pow, ← Algebra.smul_def, norm_smul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (hf _)

namespace Raw

lemma limit {Y : Type*} [NormedCommRing Y] [NormedAlgebra ℚ_[p] Y] (f : D →+* Y)
    (hf : ∀ x, ‖f (inc x)‖ ≤ 1) (k) (a) (x) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, f (mon (k+i) (a * emb (digit i x))))
      atTop (𝓝 (f (mon k a * inc x))) := by
  rw [map_mul]
  refine ((expand_limit (f.comp inc) hf x).const_mul (f (mon k a))).congr
    (fun n => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mon_mul,map_mul,mon_nat,map_mul,map_pow,map_natCast,teich_emb]; rfl

private lemma eval_ex :
    ∃ e : D →ₐ[ℚ_[p]] BDPlus p, (∀ x, e (inc x) = BPos.of x) ∧
      ∀ x, e (scalar x) = algebraMap K _ x := by
  have hu : IsUnit (BPos.of (den p)) := by
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (primeFacts p).1.ne_zero
    rw [BDPlus.isUnit,den,map_mul,map_natCast,map_mul,map_natCast,BDPlus.θ_of, ← sharp_eq,
      sharp_piT]
    exact mul_ne_zero hp hp
  let f := lift BPos.of hu
  have he (x) : f (inc x) = BPos.of x := lift_inc _ _ _
  have hs (x) : f (scalar x) = algebraMap K _ x :=
    PA.unram_ext (f:=f.comp scalar.toRingHom) (g:=algebraMap K _) (fun a => by
      change f (scalar _) = _
      rw [scalar_int, he, BDPlus.unram_of]) x
  have hc (x) : f (algebraMap ℚ_[p] _ x) = algebraMap ℚ_[p] _ x := by
    rw [← scalar.commutes,hs,← IsScalarTower.algebraMap_apply]
  exact ⟨{ f with commutes' := hc },he,hs⟩

def eval : D →ₐ[ℚ_[p]] BDPlus p := eval_ex.choose

lemma eval_inc (x : B) : eval (inc x) = BPos.of x := (eval_ex (p:=p)).choose_spec.1 x

lemma eval_scalar (x : K) : eval (scalar x) = algebraMap K _ x := eval_ex.choose_spec.2 x

lemma eval_act (g : GQp p) (x) : eval (act g x) = BDPlus.act g (eval x) :=
  ext (f:=eval.toRingHom.comp (act g)) (g:=(BDPlus.act g).toRingHom.comp eval.toRingHom)
    (fun a => by
      change eval (act g (inc a)) = BDPlus.act g (eval (inc a))
      rw [act_inc,eval_inc,eval_inc,BDPlus.act_def,BPos.map_of]; rfl) x

lemma res_teich (a : T) : BDPlus.θ p (eval (teich (emb a))) = (sharp a : ℂ_[p]) := by
  rw [teich_emb,eval_inc,BDPlus.θ_of,sharp_eq]

lemma surjective_res (y : ℂ_[p]) : ∃ z, BDPlus.θ p (eval z) = y := by
  let f := ((BDPlus.θ p).restrictScalars ℚ_[p]).comp eval
  have integral (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) : ∃ a : F, f (teich a) = x := by
    obtain ⟨a,ha⟩ := sharp_surjective (⟨x,hx⟩ : O)
    exact ⟨_, (res_teich a).trans (by rw [ha])⟩
  change ∃ z, f z = y
  rcases le_or_gt ‖y‖ 1 with h|h
  · obtain ⟨_,e⟩ := integral y h; exact ⟨_,e⟩
  have ny := norm_pos_iff.mp (zero_lt_one.trans h)
  obtain ⟨a,e⟩ := integral y⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le)
  have na : a ≠ 0 := fun he => inv_ne_zero ny (by rw [← e,he,map_zero,map_zero])
  exact ⟨teich a⁻¹, mul_right_cancel₀ (inv_ne_zero ny) (by
    rw [mul_inv_cancel₀ ny,← e,← map_mul,← map_mul,inv_mul_cancel₀ na,map_one,map_one])⟩

section

variable (p)

@[expose] def jet (n : ℕ) : D →ₐ[ℚ_[p]] BT p O n := (BPos.proj n).comp eval

lemma jet_inc (n) (x) : jet p n (inc x) = BT.of n x := by
  rw [jet,AlgHom.comp_apply,eval_inc,BPos.proj_of]

lemma jet_emb (n) (a) : ‖jet p n (teich (emb a))‖ ≤ 1 := by
  rw [teich_emb,jet_inc]; exact BT.norm_of_le ..

lemma jet_mon (n) (k) (a) :
    ‖jet p n (mon k a)‖ = (p : ℝ)⁻¹ ^ k * ‖jet p n (teich a)‖ := by
  rw [mon_eq,map_smul,norm_smul,norm_pc]

lemma jet_pi (n : ℕ) (k : ℤ) :
    ‖jet p n (mon (-k) (emb (piT p) ^ k))‖ ≤ (p : ℝ)^n := by
  have hp := primeFacts p
  let u (i : ℤ) := mon (-i) (emb (piT p)^i)
  let j := jet p n
  have a : ‖j (u 1 - 1)‖ ≤ (p : ℝ) := by
    unfold j u; rw [map_sub,map_one]
    refine (norm_sub_max ..).trans (max_le ?_ (BT.norm_one_le.trans hp.2.1.le))
    rw [jet_mon,zpow_neg,zpow_one,inv_inv,zpow_one]
    exact mul_le_of_le_one_right (by positivity) (jet_emb ..)
  have b : j (u 1 - 1)^n = 0 := by
    rw [show j (u 1 - 1) = BPos.proj n (eval (u 1 - 1)) from rfl, ← map_pow,
      BPos.proj_zero,BPos.mem_fil (eps p), ← BDPlus.ξ_def]
    apply pow_dvd_pow_of_dvd
    rw [← BDPlus.θ_zero]
    unfold u
    let θ := (BDPlus.θ p).restrictScalars ℚ_[p]
    change θ (eval _) = _
    rw [map_sub,map_one,map_sub,map_one,zpow_one,mon_eq,map_smul,map_smul]
    change pc p (-1) • BDPlus.θ p _ - 1 = _
    rw [res_teich,sharp_piT,Algebra.smul_def,pc_alg,zpow_neg,zpow_one]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.1.ne_zero))
  let v (i : ℕ) (k : ℤ) := j (u 1 - 1)^i * j (u k)
  suffices h : ∀ i, i ≤ n → ∀ k, ‖v i k‖ ≤ (p : ℝ)^n by simpa [v] using h 0 (Nat.zero_le _) k
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => intro _; unfold v; rw [b,zero_mul,norm_zero]; positivity
  | of_succ i hi ih =>
    have d (k) : ‖v i k - v i (k+1)‖ ≤ (p : ℝ)^n := by
      have g : u (k+1) = u 1 * u k := by
        unfold u; rw [mon_mul,neg_add_rev,← zpow_add₀ emb_piT_ne, add_comm (1:ℤ) k]
      rw [norm_sub_rev]
      have e : v i (k+1) - v i k = v (i+1) k := by
        unfold v; rw [g,map_mul,map_sub,map_one,pow_succ]; ring
      rw [e]; exact ih k
    intro k
    induction k using Int.induction_on with
    | zero =>
      have uz : u 0 = 1 := by simp [u,mon_teich]
      unfold v; rw [uz,map_one,mul_one]
      have hpow (m : ℕ) : ‖j (u 1 - 1)^m‖ ≤ (p : ℝ)^m := by
        induction m with
        | zero => rw [pow_zero,pow_zero]; exact BT.norm_one_le
        | succ m ih =>
          rw [pow_succ,pow_succ]
          exact (norm_mul_le ..).trans (mul_le_mul ih a (norm_nonneg _) (by positivity))
      exact (hpow i).trans (pow_le_pow_right₀ hp.2.1.le (by omega))
    | succ _ hk => exact bound_move (d _) hk
    | pred k hk =>
      refine bound_move ?_ hk
      rw [norm_sub_rev]; simpa using d (-↑k - 1)

lemma jet_teich (n : ℕ) (a : F) :
    ‖jet p n (teich a)‖ ≤ (p : ℝ)^(n+1) * ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  have hp := (primeFacts p).2
  obtain ⟨m,hl,hu⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr ha) hp.1
  let t := emb (piT p)^(-(m+1))
  have ht : ‖t‖ = (p : ℝ)^(m+1) := by
    unfold t; rw [norm_zpow,norm_piT,zpow_neg,inv_zpow,inv_inv]
  have nt := norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans (hu.trans_eq ht.symm))
  obtain ⟨b,hb⟩ := integral (x:=a/t) (by
    rw [norm_div, div_le_one (norm_pos_iff.mpr nt),ht]; exact hu.le)
  have e := jet_pi p n (-(m+1))
  rw [jet_mon,neg_neg,inv_zpow, inv_mul_le_iff₀ (zpow_pos hp.2.1 _)] at e
  calc
    _ = ‖jet p n (teich (emb b)) * jet p n (teich t)‖ := by
      rw [hb,← map_mul,← map_mul,div_mul_cancel₀ _ nt]
    _ ≤ (p : ℝ)^(m+1) * (p : ℝ)^n := (norm_mul_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (jet_emb ..)).trans e)
    _ = (p : ℝ)^(n+1) * (p : ℝ)^m := by
      rw [zpow_add₀ hp.2.1.ne',zpow_one,pow_succ]; ring
    _ ≤ _ := by gcongr

end
end Raw

namespace Frame

variable (M : Frame p)

/-- Dominance on finite sequences indexed by a consecutive set of integers. -/
lemma range_bound (k) (a : ℕ → F) {n i : ℕ} (hi : i < n) :
    ‖M.mon (k+i) (a i)‖ ≤ ‖∑ j ∈ Finset.range n, M.mon (k+j) (a j)‖ := by
  have h := M.term_le (fun j => a (j-k).toNat) (Finset.mem_image_of_mem
    (f:=fun j : ℕ => k+j) (Finset.mem_range.mpr hi))
  rw [poly,Finset.sum_image (by intro i _ j _ e; dsimp only at e; omega)] at h
  simpa using h

lemma teich_ge (a) : ‖a‖ ≤ ‖M.teich a‖ := by
  rw [norm_A,norm_lo_teich,hi_teich,norm_lo_teich,norm_pow,
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  rcases le_total ‖a‖ 1 with h|h
  · refine le_max_of_le_left ?_
    by_cases ha : a = 0
    · rw [ha,norm_zero]; positivity
    simpa using Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr ha) h M.upper.le
  · exact le_max_of_le_right (by simpa using Real.rpow_le_rpow_of_exponent_le h M.lower.le)

lemma jet_mon_le (n) (k) (a) :
    ‖Raw.jet p n (Raw.mon k a)‖ ≤ (p : ℝ)^(n+1) * ‖M.mon k a‖ := by
  rw [Raw.jet_mon, mon_eq,norm_smul,norm_pc,mul_left_comm ((p : ℝ)^(n+1))]
  exact mul_le_mul_of_nonneg_left ((Raw.jet_teich ..).trans
    (mul_le_mul_of_nonneg_left (M.teich_ge a) (by positivity))) (by positivity)

lemma jet_le (n) (z) : ‖Raw.jet p n z‖ ≤ (p : ℝ)^(n+1) * ‖M.inc z‖ := by
  obtain ⟨k,a,x,rfl⟩ := Raw.mon_repr z
  have hj := Raw.limit (Raw.jet p n).toRingHom (fun y => by
    change ‖Raw.jet p n (Raw.inc y)‖ ≤ 1; rw [Raw.jet_inc]; exact BT.norm_of_le ..) k a x
  have ha := Raw.limit M.inc.toRingHom (fun y => by simpa only [of_eq] using! M.norm_of_le y) k a x
  refine le_of_tendsto_of_tendsto' hj.norm (ha.norm.const_mul _) fun m =>
    norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i hi =>
      (M.jet_mon_le ..).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  simpa only [mon_inc] using! M.range_bound k (fun i => a * emb (digit i x)) (Finset.mem_range.mp hi)

private lemma eval_ex :
    ∃ e : M.A →ₐ[ℚ_[p]] BDPlus p, (∀ n, Continuous (fun x => BPos.proj n (e x))) ∧
      ∀ z, e (M.inc z) = Raw.eval z := by
  choose f hc hf using (fun n => extend p M.inc.toRingHom M.density
    (Raw.jet p n).toRingHom _ (M.jet_le n))
  have he n x : f n (M.inc x) = BPos.proj n (Raw.eval x) := hf n x
  choose e h using (fun x => BPos.proj_limit (fun n => f n x) (fun n =>
    M.density.induction_on x (isClosed_eq ((BT.continuous_lower _).comp (hc _)) (hc n))
      (fun _ => by rw [he,he,BPos.lower_proj])))
  let g : M.A →ₐ[ℚ_[p]] BDPlus p := {
    toFun := e
    map_zero' := BPos.proj_ext fun _ => by rw [h,map_zero,map_zero]
    map_one' := BPos.proj_ext fun _ => by rw [h,map_one,map_one]
    map_add' _ _ := BPos.proj_ext fun _ => by rw [h,map_add,map_add,h,h]
    map_mul' _ _ := BPos.proj_ext fun _ => by rw [h,map_mul,map_mul,h,h]
    commutes' _ := BPos.proj_ext fun _ => by rw [h,AlgHom.commutes,AlgHom.commutes] }
  exact ⟨g,fun n => (hc n).congr fun x => (h x n).symm,
    fun x => BPos.proj_ext fun n => (h _ n).trans (he _ _)⟩

def eval : M.A →ₐ[ℚ_[p]] BDPlus p := M.eval_ex.choose

lemma proj_continuous (n) : Continuous (fun x => BPos.proj n (M.eval x)) :=
  M.eval_ex.choose_spec.1 n

lemma eval_inc (z) : M.eval (M.inc z) = Raw.eval z := M.eval_ex.choose_spec.2 z

lemma eval_of (x) : M.eval (M.of x) = BPos.of x := by
  rw [of_eq,eval_inc,Raw.eval_inc]

lemma eval_scalar (x) : M.eval (M.scalar x) = algebraMap K _ x := by
  rw [scalar_eq,eval_inc,Raw.eval_scalar]

lemma eval_act (g : GQp p) (x) : M.eval (g • x) = BDPlus.act g (M.eval x) := by
  refine BPos.proj_ext (fun n => ?_)
  rw [BDPlus.act_def,← BPos.map_proj]
  exact M.density.induction_on x (isClosed_eq
    ((M.proj_continuous n).comp (continuous_const_smul g))
    ((BT.continuous_map _).comp (M.proj_continuous n))) (fun _ => by
      rw [act_inc,eval_inc,Raw.eval_act,eval_inc,BDPlus.act_def,BPos.map_proj])

lemma surjective_res : Function.Surjective (fun x => BDPlus.θ p (M.eval x)) := by
  intro y
  obtain ⟨z,h⟩ := Raw.surjective_res y
  exact ⟨M.inc z, by simpa [eval_inc]⟩

lemma proj_le (n) (x) : ‖BPos.proj n (M.eval x)‖ ≤ (p : ℝ)^(n+1) * ‖x‖ :=
  M.density.induction_on x (isClosed_le (M.proj_continuous n).norm (continuous_norm.const_mul _))
    (fun _ => by rw [eval_inc]; exact M.jet_le ..)

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
