module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Horizontal
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec

import OAI.NumberTheory.Transcendence.Mobile.Graph
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
# The drop after splitting

Here we use the **p-adic** smallness of the values in the trial.

* The graph samples belong to a hyperplane, varying the point of the hyperplane
  independently at each sample.
* Good grid: detect order n^(r+1) different hyperplanes using stability and the
  definition of W. Here r is the rank of the quotient by W'.
* Over p, apply the splitting bridge and choose new hyperplane samples to fit
  the de Rham change, up to a tiny error. The new hyperplanes must contain W'.
* Terminal: for the new hyperplane samples we can only detect order n^r different
  hyperplanes.

This produces an impossible drop at the mobile sensor.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Trial

open Mobile Filter Matrix Box
open Arith
open Real (exp log)

/-! ## Uniformity conventions and bounds -/

section Helpers

variable {A B : Type} [Fintype A] [Fintype B]

private def stretch (M : Matrix A B ℤ) : ℝ := ∑ i, ∑ j, ‖M i j‖

private lemma mulVec_bound (M : Matrix A B ℤ) {x : B → ℤ} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) (i : A) :
    ‖(M *ᵥ x) i‖ ≤ stretch M * R := by
  change ‖∑ j, M i j * x j‖ ≤ _
  calc
    _ ≤ ∑ j, ‖M i j‖ * R := norm_sum_le_of_le _ fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx _) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
          (by intros; positivity) (Finset.mem_univ i)) hR

omit [Fintype B] in
private lemma frac_eq (n : ℕ) (x : B → ℤ) :
    frac n x = (n : ℂ)⁻¹ • ivec ℂ x :=
  funext fun _ => div_eq_inv_mul ..

omit [Fintype B] in
private lemma frac_le {n : ℕ} (hn : 0 < n) {x : B → ℤ} {i : B} {R : ℝ}
    (hx : ‖x i‖ ≤ R * n) : ‖frac n x i‖ ≤ R := by
  simpa only [frac, norm_div, Complex.norm_intCast, Complex.norm_natCast,
    div_le_iff₀ (show (0 : ℝ) < n by positivity)] using! hx

private lemma eventually_all_le {X : Type} {L : Filter X} {g : X → ℝ}
    (hg : Tendsto g L atTop) (f : B → ℝ) :
    ∀ᶠ x in L, ∀ i, f i ≤ g x :=
  eventually_all.mpr fun _ => hg.eventually (eventually_ge_atTop _)

/-- Samples with integral parameter matrix. -/
private abbrev series {c : Config} (M : Matrix A B ℤ) (l : Labels B c) :=
  family c (M.map (Int.castRingHom qbar)) l

private lemma series_valid {c : Config} (M : Matrix A B ℤ) (l : Labels B c)
    {b : ℝ} (hb : ∀ i j, ‖M i j‖ ≤ exp b) (h0 : 0 ≤ c.ℓ)
    (hℓ : b + log (Fintype.card A) + log (Fintype.card B) + 1 ≤ c.ℓ) :
    (series M l).Valid := by
  refine ⟨_, Emb.light_arch c.ℓ, fun v => v.arch_nonneg h0, (Emb.mean_arch _).le, ?_⟩
  intro v u hu s i
  unfold Emb.arch
  split
  · refine (family_bound v.cHom ?_ hu s i).trans (Real.exp_le_exp.mpr hℓ)
    intro i j
    rw [map_apply, Int.coe_castRingHom, map_intCast]
    apply le_trans _ (hb i j)
    simpa using (norm_zsmul_le (M i j) (1 : completedAt v.base))

  · rename_i hv
    have := completedAt.isUltrametricDist hv
    refine family_bound_ultra v.cHom ?_ hu s i
    intro i j
    rw [map_apply, Int.coe_castRingHom, map_intCast, Real.exp_zero]
    exact IsUltrametricDist.norm_intCast_le_one _ _

/-- Specialization of family_apply from Mobile.Graph. -/
private lemma series_apply {R : Type} [Field R] {c : Config}
    (M : Matrix A B ℤ) (l : Labels B c) (σ : qbar →+* R)
    (u : A ⊕ (Sample B c × Bool × B) → R) (s : Sample B c) :
    (series M l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* M.map (Int.castRingHom R))
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change MvPolynomial.eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', Int.coe_castRingHom, map_intCast]

end Helpers

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {I : Type} [Fintype I] {d : I →₀ ℕ} {T : Trial p K d}
  {r : ℕ} (F : Frame T.W' r) {c : Config}

/-! ## Terminal planes -/

section Lift

variable {n : ℕ} [NeZero n]

private def stdLift {B : Type} (x : B → ZMod n) : B → ℤ := fun i => (x i).val

private lemma reduce_stdLift {B : Type} (x : B → ZMod n) :
    ivec (ZMod n) (stdLift x) = x := by ext; simp [ivec_apply, stdLift]

private lemma stdLift_bound {B : Type} (x : B → ZMod n) (i : B) :
    ‖stdLift x i‖ ≤ n := by
  unfold stdLift
  generalize hy : (x i).val = y
  simpa using (Nat.cast_le (α := ℝ)).mpr (hy ▸ (x i).val_lt.le : y ≤ n)

private def projectMod (x : Box d → ZMod n) :=
  F.proj.map (Int.castRingHom (ZMod n)) *ᵥ x

/-- Lift with projection equal to the standard lift of the projected label.
The components are still O(n), by the integral section. -/
private def corrected (x : Box d → ZMod n) : Box d → ℤ :=
  (1 - F.lift * F.proj) *ᵥ stdLift x + F.lift *ᵥ stdLift (projectMod F x)

private lemma reduce_corrected (x : Box d → ZMod n) :
    reduce n (corrected F x) = x := by
  change ivec (ZMod n) _ = _
  rw [corrected, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, ivec_mulVec,
      ivec_mulVec, ivec_mulVec, reduce_stdLift, reduce_stdLift]
  exact sub_add_cancel _ _

omit [NeZero n] in
private lemma proj_corrected (x : Box d → ZMod n) :
    F.proj *ᵥ corrected F x = stdLift (projectMod F x) := by
  rw [corrected, mulVec_add, mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, mulVec_mulVec,
    F.proj_lift]
  simp

private def terminalCost := stretch (1 - F.lift * F.proj) + stretch F.lift

private lemma frac_corrected (x : Box d → ZMod n) (i : Box d) :
    ‖frac n (corrected F x) i‖ ≤ terminalCost F := by
  apply frac_le (NeZero.pos n)
  rw [corrected, Pi.add_apply, terminalCost, add_mul]
  exact (norm_add_le ..).trans (add_le_add (mulVec_bound _ (by positivity) (stdLift_bound _) _)
    (mulVec_bound _ (by positivity) (stdLift_bound _) _))

end Lift

/-- Every terminal specialization gives points on at most n^r planes.
Pick a row after specialization (with fallback if zero), then observe its
pullback factors through the rank-r projection by stability. Corrected lifts
of the labels give exact control of the projection, hence the count. -/
private lemma terminal (h : T.Stable) (hn : 0 < c.n) (hs : terminalCost F ≤ exp c.frameBound)
    (hr : (c.n : ℝ)^r ≤ c.planeCount) (l : Labels (Box d) c)
    (σ : GQ) (g : GL (Box d) (ZMod c.n)) :
    Terminal (series F.proj l) ((rep d).period (LogData.zero K I)) σ g := by
  intro u _
  have : NeZero c.n := ⟨hn.ne'⟩
  let P := (rep d).period (LogData.zero K I)
  obtain ⟨f, hf, hfW, hf0⟩ : ∃ f, f ≠ 0 ∧ Kills T.W' f ∧
      ∀ s, f ⬝ᵥ (series F.proj l).atPlace (conjHom σ) u s = 0 := by
    by_cases hz : (fun i => u (Sum.inl i)) ᵥ* F.proj.map (Int.castRingHom ℂ) = 0
    · obtain ⟨f, hf, hfW⟩ := h.exists_nonzero_kills
      exact ⟨f, hf, hfW, fun s => by erw [series_apply, hz]; simp [skew]⟩
    · exact ⟨_, hz, F.kills _, fun s => by erw [series_apply]; exact dotProduct_skew ..⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, f ᵥ* P.val = κ ᵥ* F.proj.map (Int.castRingHom ℂ) :=
    F.factor (h.kills_W'_mat hfW tatePeriodUnit)
  let vals (x : Fin r → ZMod c.n) := (c.n : ℂ)⁻¹ • (κ ⬝ᵥ ivec ℂ (stdLift x))
  let y s := g.val *ᵥ l s
  refine ⟨fun s => corrected F (y s), f ᵥ* P.val, Finset.univ.image vals,
    fun s => reduce_corrected F _, fun s i => (frac_corrected F _ _).trans hs, ?_, ?_, ?_⟩
  · intro he
    apply hf
    rw [← vecMul_one f, ← P.mul_inv, ← vecMul_vecMul, he, zero_vecMul]
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    simpa using hr
  · intro s
    rw [← dotProduct_mulVec, P_sumPoint, dotProduct_add, hf0, zero_add,
      dotProduct_mulVec, hκ, frac_eq, dotProduct_smul, ← dotProduct_mulVec, ← ivec_mulVec,
      proj_corrected]
    exact Finset.mem_image_of_mem vals (Finset.mem_univ _)

/-! ## Sample bridge -/

private def D (T : Trial p K d) := (rep d).gl 1 (-T.z)

private lemma D_bound {x : Box d → ℂ_[p]} (hx : UnitBound x) :
    UnitBound (T.D.val *ᵥ x) := by
  intro i
  change ‖∑ j, _‖ ≤ 1
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  change ‖(rep d).mat 1 (-T.z) i j * x j‖ ≤ 1
  rw [mat_eq, inv_one, Units.val_one, one_pow, one_smul, raw_apply, one_pow, mul_one, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hx j)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans ?_
  rw [Finsupp.prod, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro a _
  rw [norm_pow, Pi.neg_apply, norm_neg]
  exact pow_le_one₀ (norm_nonneg _) (T.norm_z_lt_one a).le

private abbrev start (T : Trial p K d) (m : ℕ) (l : Labels (Box d) c) :=
  graph c (T.row qbar m) l

private lemma start_apply (m : ℕ) (l : Labels (Box d) c) (σ : qbar →+* ℂ_[p])
    (u : (T.start m l).Param → ℂ_[p]) (s : Sample (Box d) c) :
    (T.start m l).atPlace σ u s =
      skew (u (Sum.inl ()) • T.row ℂ_[p] m)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  refine (series_apply (replicateRow Unit (T.f m)) l σ u s).trans ?_
  congr 1
  ext i
  simp [vecMul, dotProduct, row_apply]

private lemma skew_sub {B R : Type} [Fintype B] [CommRing R] (f g x y : B → R) :
    skew f x y - skew g x y = skew (f - g) x y := by
  simp only [skew, sub_dotProduct, sub_smul]; abel

private lemma skew_GL {B R : Type} [Fintype B] [DecidableEq B] [CommRing R]
    (D : GL B R) (f x y : B → R) :
    D.val *ᵥ skew f x y = skew (f ᵥ* (D⁻¹).val) (D.val *ᵥ x) (D.val *ᵥ y) := by
  simp [skew, mulVec_sub, dotProduct_mulVec, vecMul_vecMul, mulVec_smul]

/-- Match samples after splitting: in the skew parametrization, transport both
vector parameters and change the row contragrediently, then remove its constant
entry. Stability puts the result in the terminal series. The error from removing
the constant entry is tiny precisely because the polynomial value is tiny. -/
private lemma bridge (h : T.Stable) (m : ℕ) (H : ℝ)
    (hW : Kills T.W (T.row ℂ_[p] m))
    (ht : ‖T.row ℂ_[p] m ⬝ᵥ pt d T.z‖ ≤ exp (-c.stepPrec H))
    (l : Labels (Box d) c) (σ τ : qbar →+* ℂ_[p]) (g : GL (Box d) (ZMod c.n)) :
    SampleBridge (T.start m l) (series F.proj (fun s => g.val *ᵥ l s)) σ τ T.D g H := by
  refine ⟨fun _ => rfl, ?_⟩
  intro u hu
  let a := u (Sum.inl ())
  let f := (a • T.row ℂ_[p] m) ᵥ* (T.D⁻¹).val
  have hd : (T.D⁻¹).val = (rep d).mat 1 T.z := by simp [D, AffRep.inv_gl]
  have hf : Kills T.W f := by
    unfold f
    rw [hd]
    apply h.kills_mat
    intro x hx
    rw [smul_dotProduct, hW x hx, smul_zero]
  have herr : ‖f 0‖ ≤ exp (-c.stepPrec H) := by
    rw [← mul_one (f 0), ← dotProduct_single]
    unfold f
    rw [hd, ← dotProduct_mulVec, mat_mulVec_origin, inv_one, Units.val_one, one_pow,
      one_smul, smul_dotProduct, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans ht
  obtain ⟨κ, hκ⟩ := F.factor (h.kills_W'_zap hf)
  let v (s : Sample (Box d) c) (b : Bool) := T.D.val *ᵥ (fun i => u (Sum.inr (s,b,i)))
  refine ⟨Sum.elim κ (fun t => v t.1 t.2.1 t.2.2), fun s i => ?_⟩
  rw [series_apply, start_apply, skew_GL]
  change ‖(skew (κ ᵥ* _) (v s false) (v s true) - skew f (v s false) (v s true)) i‖ ≤ _
  rw [skew_sub, ← hκ, sub_right_comm, sub_self, zero_sub]
  have hv (b : Bool) : UnitBound (v s b) := D_bound (fun _ => hu _)
  refine norm_skew_ultra ?_ (hv _) (hv _) _
  intro j
  by_cases hj : j = 0
  · simpa [hj] using herr
  · simp [hj]; positivity

private lemma collapse [NumberField K] (h : T.Stable)
    (hn : 0 < c.n) (hs : terminalCost F ≤ exp c.frameBound)
    (hr : (c.n : ℝ)^r ≤ c.planeCount) (hcp : c.n.Coprime p)
    (hmass : c.mass ≤ (Module.finrank ℚ K : ℝ)⁻¹)
    (valid_end : ∀ l : Labels (Box d) c, (series F.proj l).Valid)
    {J : Type} [Fintype J] [DecidableEq J]
    {w w' : World (Box d) c J}
    (hw : Torus.Ready (rep d) T.logData w)
    (hw' : Torus.Ready (rep d) (LogData.zero K I) w')
    (hb : Torus.Splits (rep d) T.logData w w')
    (m : ℕ) (hW : Kills T.W (T.row ℂ_[p] m))
    (ht : ‖T.row ℂ_[p] m ⬝ᵥ pt d T.z‖ ≤ exp (-c.stepPrec w.H))
    (l : Labels (Box d) c) (valid_start : (T.start m l).Valid) :
    Collapse w (T.start m l) 1 := by
  have hterm (l' : Labels (Box d) c) : Collapse w' (series F.proj l') 0 := by
    rw [Collapse]
    refine ⟨hw'.valid, valid_end _, hw'.localizes, (Often.fixing K).mono hmass fun σ hσ => ?_⟩
    refine ⟨_, hw'.remarks ⟨σ, hσ⟩, ?_⟩
    rw [hw'.period]
    exact terminal F h hn hs hr l' _ _
  obtain ⟨S, -, hell⟩ := T.exists_split c.n hcp
  rw [Collapse]
  refine ⟨hw.valid, valid_start, .inr ⟨p, inferInstance, S.tau, ?_⟩⟩
  refine (Often.fixing K).mono hmass fun σ hσ => ?_
  have hb' := hb p S ⟨σ, hσ⟩
  rw [hell] at hb'
  exact ⟨_, _, ⟨_, _, _, hb', bridge F h m _ hW ht l _ _ _⟩, hterm _⟩

/-! ## Good grid -/

private abbrev Grid (n r : ℕ) := Fin n × (Fin r → Fin n)

private lemma card_grid (n r : ℕ) : Fintype.card (Grid n r) = n ^ (r+1) := by
  simp [Grid, pow_succ']

/-- Family of n^(r+1) possible lifts. -/
private def offset {n : ℕ} (x : Grid n r) : Box d → ℤ :=
  Pi.single 0 x.1.val + F.lift *ᵥ (fun i => (x.2 i).val)

private lemma offset_bound {n : ℕ} (hn : 0 < n) (x : Grid n r) (i : Box d) :
    ‖frac n (offset F x) i‖ ≤ 1 + stretch F.lift := by
  have hv (v : Fin n) : ‖(v.val : ℤ)‖ ≤ n := by simp
  apply frac_le hn
  rw [offset, Pi.add_apply, add_mul, one_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ (mulVec_bound _ (by positivity) (fun _ => hv _) _))
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]

private lemma proj_offset {n : ℕ} (x : Grid n r) :
    F.proj *ᵥ offset F x = fun i => ((x.2 i).val : ℤ) := by
  rw [offset, mulVec_add, mulVec_mulVec, F.proj_lift, one_mulVec,
    (F.ker _).mpr (T.single_mem_W' _), zero_add]

private lemma offset_sep {n : ℕ} (h : T.Stable) {x y : Grid n r} (hne : x ≠ y) :
    offset F x - offset F y ∉ T.W := by
  intro hxy
  have hp := (F.ker _).mpr (h.W_le_W' hxy)
  rw [mulVec_sub, proj_offset, proj_offset, sub_eq_zero] at hp
  have hv : x.2 = y.2 := by
    funext i; exact Fin.ext (Int.ofNat_inj.mp (congrFun hp i))
  have h0 := h.zero_coord hxy
  rw [offset, offset, hv, add_sub_add_right_eq_sub] at h0
  simp [sub_eq_zero] at h0
  exact hne (Prod.ext (Fin.ext h0) hv)

private def readAt (n m : ℕ) (x : Grid n r) : ℂ :=
  T.row ℂ m ⬝ᵥ T.P.val *ᵥ frac n (offset F x)

private lemma read_sep_one {n : ℕ} (hn : 0 < n) (h : T.Stable) {x y : Grid n r} (hne : x ≠ y) :
    ∃ C, ∀ᶠ m in tail,
      exp (-(C*T.b m)) ≤ ‖readAt F n m x - readAt F n m y‖ := by
  obtain ⟨C, hC⟩ := T.separation (offset_sep F h hne)
  use C + 1
  filter_upwards [hC, (Real.tendsto_exp_atTop.comp T.tail_b).eventually
    (eventually_ge_atTop (n : ℝ))] with m hm hn'
  rw [readAt, readAt, ← dotProduct_sub, ← mulVec_sub, frac_eq, frac_eq, ← smul_sub,
    ← map_sub, mulVec_smul, dotProduct_smul, norm_smul, norm_inv, Complex.norm_natCast]
  have hi := inv_anti₀ (by positivity) (show (n : ℝ) ≤ exp (T.b m) from hn')
  rw [add_mul, one_mul, neg_add_rev, Real.exp_add, Real.exp_neg (T.b m)]
  exact mul_le_mul hi hm (Real.exp_pos _).le (by positivity)

/-- Their period readings are separated on the tail,
with a rate possibly depending on n. -/
private lemma read_sep {n : ℕ} (hn : 0 < n) (h : T.Stable) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ m in tail,
      ∀ x y : Grid n r, x ≠ y →
        exp (T.b m - C*T.b m) ≤ ‖readAt F n m x - readAt F n m y‖ := by
  simp only [eventually_all]
  intro x y hne
  obtain ⟨c, hc⟩ := read_sep_one F hn h hne
  filter_upwards [eventually_ge_atTop (c+1)] with C hC
  filter_upwards [hc, T.tail_b.eventually (eventually_ge_atTop 0)] with m hm hb
  refine (Real.exp_le_exp.mpr ?_).trans hm
  linarith only [mul_le_mul_of_nonneg_right hC hb]

private lemma good (m : ℕ)
    (hn : 0 < c.n)
    (hs : 1 + stretch F.lift ≤ exp c.s)
    (hD : c.D (Box d) ≤ c.n ^ (r+1))
    (hP : GLBound c.s T.P)
    (hb : 1 ≤ T.b m) (hsb : (c.s : ℝ) ≤ T.b m)
    (hcard : log (Fintype.card (Box d)) ≤ T.b m)
    (hell : 10 * T.b m ≤ c.ℓ)
    (hsep : ∀ x y : Grid c.n r, x ≠ y →
      exp (T.b m - c.ℓ) ≤ ‖readAt F c.n m x - readAt F c.n m y‖) :
    ∃ l : Labels (Box d) c, (T.start m l).Good T.P ∧ (T.start m l).Valid := by
  obtain ⟨e⟩ : Nonempty (Fin (c.D (Box d)) ↪ Grid c.n r) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_grid, Fintype.card_fin]; exact hD)
  have hm := Real.exp_le_exp.mpr hsb
  have hPb : GLBound (T.b m) T.P :=
    ⟨fun i j => (hP.1 i j).trans hm, fun i j => (hP.2 i j).trans hm⟩
  have hf : ∀ i, ‖refHom (T.row qbar m i)‖ ≤ exp (T.b m) := by
    intro i; rw [map_row, row_apply, Complex.norm_intCast]; exact T.f_bound _ _
  have heq : refHom ∘ T.row qbar m = T.row ℂ m := funext (T.map_row refHom m)
  obtain ⟨l, -, hl⟩ := exists_good_graph (U := c.ℓ) hsb hb hcard hell hPb (T.row_ne _ _) hf
    (offset F ∘ e) (fun j i => (offset_bound F hn _ i).trans hs)
    (fun j k hjk => by rw [heq]; exact hsep _ _ (e.injective.ne hjk))
  refine ⟨l, hl.good, series_valid (replicateRow Unit (T.f m)) l (fun _ => T.f_bound m)
    (by linarith only [hb, hell]) ?_⟩
  simp; linarith only [hb, hell, hcard]

/-! ## Choosing the scales -/

private structure Levels (p b r s k n : ℕ) : Prop where
  many : 200 * b * k ≤ n ^ (r+1)
  few : (n : ℝ)^r ≤ (k : ℝ) ^ (1 - (s : ℝ)⁻¹)
  coprime : n.Coprime p
  minN : exp ((s : ℝ)^250) ≤ n
  minK : exp ((s : ℝ)^1000) ≤ k
  logN : log n ≤ exp s
  logK : log k ≤ exp s

/-- We can fit k strictly between n^r and n^(r+1):
choose n=m^2, k=m^(2r+1), m close enough to exp(s^1000)
while prime to p. -/
private lemma levels_exist (p b r : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ s in atTop, ∃ k n, Levels p b r s k n := by
  obtain ⟨z, hz⟩ := exists_nat_gt (exp 1)
  let q := p*z+1
  have hq : 0 < q := Nat.succ_pos _
  have hp2 : 1 ≤ log (q : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hz.le.trans (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left z hp.out.pos).trans (Nat.le_succ _)))
  filter_upwards [eventually_ge_atTop (2*r+1), eventually_ge_atTop (200*b),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((Real.tendsto_exp_div_pow_atTop 1000).eventually
        (eventually_ge_atTop ((2*r+2)* log (q : ℝ))))] with s hs hsb he
  have hs' : (2:ℝ)*r+1 ≤ s := by exact_mod_cast hs
  have hs1 : 1 ≤ (s:ℝ) := by linarith only [hs', Nat.cast_nonneg (α := ℝ) r]
  let m := q^(s^1000)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by exact pow_pos hq _)
  have hmpos : (0 : ℝ) < m := by positivity
  have hl : log (m : ℝ) = (s : ℝ)^1000 * log (q : ℝ) := by simp [m, Real.log_pow]
  have hx : exp ((s : ℝ)^1000) ≤ m := by
    rw [← Real.le_log_iff_exp_le hmpos, hl]
    exact le_mul_of_one_le_right (by positivity) hp2
  have hlog (j : ℕ) (hj : (j : ℝ) ≤ 2*r+2) : log (↑(m^j) : ℝ) ≤ exp s := by
    rw [Nat.cast_pow, Real.log_pow]
    refine (mul_le_mul_of_nonneg_right hj (Real.log_nonneg hm)).trans ?_
    rw [hl, mul_comm ((s : ℝ)^1000), ← mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp he
  have hc : m.Coprime p := by
    apply Nat.Coprime.pow_left
    simp [q]
  clear_value m
  refine ⟨m^(2*r+1), m^2, ?_, ?_, ?_, ?_, ?_,
    hlog 2 (by push_cast; linarith only [Nat.cast_nonneg (α := ℝ) r]),
    hlog _ (by push_cast; linarith only)⟩
  · rw [← pow_mul, show 2*(r+1) = (2*r+1)+1 by omega, pow_succ' m (2*r+1)]
    apply Nat.mul_le_mul_right
    refine hsb.trans (Nat.cast_le (α := ℝ) |>.mp ?_)
    exact (le_self_pow₀ hs1 (by decide : (1000:ℕ) ≠ 0)).trans
      ((le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hx))
  · rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast_mul hmpos.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hm ?_
    push_cast
    rw [mul_sub, mul_one, ← div_eq_mul_inv]
    linarith only [show ((2:ℝ)*r+1)/s ≤ 1 from (div_le_one (by positivity)).mpr hs']
  · exact hc.pow_left _
  · rw [Nat.cast_pow]
    refine le_trans ?_ (hx.trans (le_self_pow₀ hm (by decide)))
    exact Real.exp_le_exp.mpr (pow_le_pow_right₀ hs1 (by decide))
  · rw [Nat.cast_pow]
    exact hx.trans (le_self_pow₀ hm (by omega))

private lemma valid_end (s k n : ℕ) :
    ∀ᶠ ℓ in atTop, ∀ l : Labels (Box d) {s,k,n,ℓ}, (series F.proj l).Valid := by
  obtain ⟨b, hb⟩ := (eventually_all_le Real.tendsto_exp_atTop
    (fun x : Fin r × Box d => ‖F.proj x.1 x.2‖)).exists
  filter_upwards [eventually_ge_atTop 0,
    eventually_ge_atTop (b + log (Fintype.card (Fin r)) + log (Fintype.card (Box d)) + 1)] with
    ℓ h0 hℓ l
  exact series_valid _ _ (fun i j => hb (i,j)) h0 hℓ

private lemma false_of_stable [NumberField K] (h : T.Stable)
    (torus : Torus.Spec) (mobile : MobilePrinciple) : False := by
  obtain ⟨r, ⟨F⟩⟩ := T.exists_frame
  obtain ⟨s₁, hs₁⟩ := torus K _ _ (rep d) T.logData
  obtain ⟨s₂, hs₂⟩ := mobile
  let b := Fintype.card (Box d)
  have nat : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hmass : ∀ᶠ s : ℕ in atTop,
      exp (-((s:ℝ)^2)) ≤ (Module.finrank ℚ K : ℝ)⁻¹ := by
    have : 0 < Module.finrank ℚ K := Module.finrank_pos
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp nat))
        (Iic_mem_nhds (by positivity : 0 < (Module.finrank ℚ K : ℝ)⁻¹))
  suffices ∀ᶠ _ : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [eventually_ge_atTop s₁, eventually_ge_atTop s₂, eventually_ge_atTop b,
    (Real.tendsto_exp_atTop.comp nat).eventually (eventually_ge_atTop (1 + stretch F.lift)),
    (Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 200 ≠ 0)).comp nat)).eventually
      (eventually_ge_atTop (terminalCost F)), hmass, levels_exist p b r]
    with s htor hmob hdim hoff hcost hmass' lev
  obtain ⟨k, n, H⟩ := lev
  have hn := (Real.exp_pos _).trans_le H.minN
  have hn' : 0 < n := Nat.cast_pos.mp hn
  obtain ⟨C, hsep, hC⟩ := ((read_sep F hn' h).and (eventually_ge_atTop 10)).exists
  have hel : Tendsto (fun m => C*T.b m) tail atTop :=
    T.tail_b.const_mul_atTop (lt_of_lt_of_le (by norm_num) hC)
  let prec := exp ((s:ℝ)^10) * (exp ((s:ℝ)^40) * ((k:ℝ)^1000 * C))
  suffices ∀ᶠ _ in tail, False from this.exists.choose_spec
  filter_upwards [hsep, (T.tiny prec).filter_mono tail_le, h.eventually_kills,
    T.tail_b.eventually (eventually_ge_atTop 1),
    T.tail_b.eventually (eventually_ge_atTop (s : ℝ)),
    T.tail_b.eventually (eventually_ge_atTop (log (b:ℝ))),
    hel.eventually (eventually_ge_atTop (log n)),
    hel.eventually (eventually_ge_atTop ((k:ℝ)^(b+10))),
    hel.eventually (valid_end F s k n),
    hel.eventually (hs₁ s htor k n H.logN H.logK)]
    with m hm ht hW hb hsb hcard hlog hk hend hworld
  let c : Config := {s, k, n, ℓ := C*T.b m}
  have hc : c.Valid (Box d) :=
    ⟨Fintype.card_pos, hdim, H.minK, H.minN, (Real.log_le_iff_le_exp hn).mp hlog, hk⟩
  obtain ⟨J, _, _, _, hJ, w, w', hw, hw', hbridge⟩ := hworld hc
  have hP : w.P false = T.P := hw.period
  obtain ⟨l, hl, hl'⟩ := good F (c := c) m hn' hoff H.many
    (hP ▸ hw.valid.P_bound false) hb hsb hcard
    (mul_le_mul_of_nonneg_right hC (by positivity)) hm
  refine hs₂ _ c hmob hc J hJ w (T.start m l) hw.good (hP.symm ▸ hl) 1 ?_ ?_
  · rw [Nat.cast_one, Config.maxDepth]; exact Real.one_le_exp (by positivity)
  refine collapse (c := c) F h hn' hcost H.few H.coprime hmass' hend hw hw' hbridge m
    (kills_ivec _ _ hW) (ht.trans ?_) l hl'
  rw [Real.exp_le_exp, neg_le_neg_iff]
  rw [Config.stepPrec]
  refine (mul_le_mul_of_nonneg_left hw.height (Real.exp_pos _).le).trans ?_
  rw [Config.goodPrec]
  unfold prec
  rw [mul_assoc _ _ (T.b m), mul_assoc _ _ (T.b m), mul_assoc _ _ (T.b m)]

end OAI.NumberTheory.Transcendence.PadicLogarithms.Trial

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

public theorem Trial.Stable.impossible {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
    [NumberField K] {I : Type} [Fintype I] {d : I →₀ ℕ} {T : Trial p K d}
    (h : T.Stable) (torus : Torus.Spec) (mobile : Mobile.MobilePrinciple) : False :=
  Trial.false_of_stable h torus mobile

end OAI.NumberTheory.Transcendence.PadicLogarithms
