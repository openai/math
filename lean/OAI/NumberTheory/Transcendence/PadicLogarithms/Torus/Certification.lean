module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Localization
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Threading and certifying torus models

Here we lift relative-rank and error estimates from each slot to
the full move, and isolate sufficient scale inequalities to certify
a model (`Model.Criteria.ready`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Mobile Matrix MatrixApprox

/-! ### Threading estimates -/

namespace Thread

open scoped Kronecker

variable {I J Z : Type}

abbrev Idle (i : I) (J : Type) := {t // t ≠ i} → J

variable [DecidableEq I]

def unpair (i : I) : ((I → J) × Z) ≃ (Idle i J × J × Z) :=
  (Equiv.prodCongr
    ((Equiv.piSplitAt i (fun _ => J)).trans (Equiv.prodComm _ _))
    (Equiv.refl _)).trans (Equiv.prodAssoc ..)

variable [Fintype I] [DecidableEq J]

/-- Act in one slot. -/
def lift (i : I) (A : Blocks J Z ℂ) : Big (I → J) Z ℂ :=
  ((1 : Matrix (Idle i J) (Idle i J) ℂ) ⊗ₖ flat A).submatrix (unpair i) (unpair i)

theorem part_lift (i : I) (A : Blocks J Z ℂ) (j k : I → J) :
    part (lift i A) j k = if ∀ t, t ≠ i → j t = k t then A (j i) (k i) else 0 := by
  ext z z'
  change (1 : Matrix (Idle i J) (Idle i J) ℂ) (fun t => j t) (fun t => k t)
      * A (j i) (k i) z z' = _
  rw [Matrix.one_apply]
  simp only [funext_iff, Subtype.forall]
  split <;> simp

theorem small_lift (i : I) {A : Blocks J Z ℂ} {a : ℝ} (h : MatSmall a (flat A)) :
    MatSmall a (lift i A) := by
  unfold lift
  apply MatSmall.submatrix
  exact (MatSmall.one.kronecker h).mono (zero_add a).le

variable [Fintype J] [Fintype Z]

theorem near_lift (i : I) {A B : Blocks J Z ℂ} {a r : ℝ}
    (h : Near (r * Fintype.card (J × Z)) a (flat A) (flat B)) :
    Near (r * Fintype.card ((I → J) × Z)) a (lift i A) (lift i B) := by
  unfold lift
  apply Near.submatrix
  refine (h.kronecker_left MatSmall.one).mono ?_ (zero_add a).le
  rw [Fintype.card_congr (unpair i), Fintype.card_prod (α := Idle i J), Nat.cast_mul]
  exact (mul_left_comm ..).le

variable [DecidableEq Z]

theorem part_partial (A : I → Blocks J Z ℂ) {l : List I} (hl : l.Nodup)
    (j k : I → J) :
    part (l.map (fun i => lift i (A i))).prod j k =
      if ∀ t, t ∉ l → j t = k t then
        (l.map (fun i => A i (j i) (k i))).prod else 0 := by
  induction l generalizing j with
  | nil =>
    ext
    simp [part, ← funext_iff, Matrix.one_apply]
    by_cases h : j = k <;> simp [h, Matrix.one_apply]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let m : I → J := Function.update j i (k i)
    have hmi : m i = k i := Function.update_self ..
    have hm (t) (h : t ≠ i) : j t = m t := (Function.update_of_ne h _ _).symm
    rw [List.map_cons, List.prod_cons, part_mul, Finset.sum_eq_single m]
    · have hu : (∀ t, t ∉ l → m t = k t) ↔ (∀ t, t ∉ i::l → j t = k t) := by
        simp only [List.mem_cons, not_or]
        constructor
        · exact fun h t ht => (hm t ht.1).trans (h t ht.2)
        · intro h t ht
          by_cases he : t = i
          · simpa [he] using hmi
          · exact (hm t he).symm.trans (h t ⟨he,ht⟩)
      have hv : l.map (fun t => A t (m t) (k t)) = l.map (fun t => A t (j t) (k t)) := by
        refine List.map_congr_left fun t ht => ?_
        rw [hm t (by rintro rfl; contradiction)]
      simp only [part_lift, ite_eq_left hm, hmi, ih hl, hu, hv, List.map_cons, List.prod_cons]
      split
      · rfl
      · exact mul_zero _
    · intro x _ hx
      rw [part_lift, ih hl]
      split
      next h =>
        rw [ite_eq_right, mul_zero]
        intro h'
        apply hx
        funext t
        by_cases he : t = i
        · subst t; exact (h' i hi).trans hmi.symm
        · exact (h t he).symm.trans (hm t he)
      next => exact zero_mul _
    · simp

theorem lift_thread (A : I → Blocks J Z ℂ) :
    run (fun i => lift i (A i)) = thread A := by
  refine part_ext fun j k => ?_
  rw [part_thread, run, part_partial A (Finset.nodup_toList _), ite_eq_left (by simp)]
  rfl

variable {A B : I → Blocks J Z ℂ} {a r D p : ℝ}

def loss (I : Type) [Fintype I] (a D : ℝ) : ℝ :=
  Fintype.card I * (a + D + 2)

theorem small (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) :
    MatSmall (loss I a D) (thread A) := by
  rw [← lift_thread, run]
  refine (MatSmall.list_prod (fun i _ => small_lift i (ha i))).mono ?_
  rw [Finset.length_toList, Finset.card_univ, loss]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem near (hD : Real.log (Fintype.card ((I → J) × Z)) ≤ D) (hd : 0 ≤ D)
    (ha : ∀ i, MatSmall a (flat (A i))) (ha0 : 0 ≤ a) (hp : 0 ≤ p)
    (h : ∀ i, Near (r * Fintype.card (J × Z)) (-(p + loss I a D)) (flat (A i)) (flat (B i))) :
    Near ((Fintype.card I * r) * Fintype.card ((I → J) × Z)) (-p) (thread A) (thread B) := by
  rw [← lift_thread, ← lift_thread, run, run]
  have hc : 0 ≤ a + (p + loss I a D) := by unfold loss; positivity
  refine (Near.list_prod hc
    (fun i _ => (near_lift i (h i)).mono le_rfl (by linarith))
    (fun i _ => small_lift i (ha i))).mono ?_ ?_
  · rw [Finset.length_toList, Finset.card_univ, mul_assoc]
  · rw [Finset.length_toList, Finset.card_univ, loss]
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end Thread

open Real (exp)

variable {I B : Type} [Fintype B] [DecidableEq B]
    {K : IntermediateField ℚ ℂ} {A : AffRep I B} {L : LogData K I}
    {c : Config} {m : ℕ}

/-! ### Certification inequalities -/

def probePath (A : AffRep I B) (a : B) : GL B ℤ := path A (A.probe a)

def probeWind (A : AffRep I B) (v : Bool) (a : B) : I → ℤ :=
  if v then -A.probe a else A.probe a

def probeLog (A : AffRep I B) (L : LogData K I) (v : Bool) (a : B) (i : I) : ℂ :=
  periodShift (edge L.ell v i) (probeWind A v a i)

structure Den (L : LogData K I) (d : ℕ) : Prop where
  pos : 0 < d
  cleared {F : Type} [NormedField F] [IsUltrametricDist F] (σ : qbar →+* F) (v : Bool) (i : I) :
    Cleared (integers F) d (σ (alpha L v i))⁻¹

structure Fixed (A : AffRep I B) (L : LogData K I) (s : ℝ) : Prop where
  ell (v : Bool) (i : I) : ‖edge L.ell v i‖ ≤ s
  alphaBound (σ : qbar →+* ℂ) (v : Bool) (i : I) : ‖(σ (alpha L v i))⁻¹‖ ≤ exp s
  P (v : Bool) : GLBound s (A.gl tatePeriodUnit (vertex L.ell v))
  probe (a : B) : GLBound s (probePath A a)
  probeLog_le (v : Bool) (a : B) (i : I) : ‖probeLog A L v a i‖ ≤ s
  probeReads : ∃ U, MatSmall s U ∧ U * reads A.reader (probePath A) = 1
  frame (b : I → ℤ) : (∀ i, |(b i : ℝ)| ≤ exp (s^110)) → GLBound (s^200) (path A b)

/-- Parameters used in localization. -/
structure Cover where
  len : ℕ
  freq : ℕ
  prec : ℝ
  width : ℕ
  rank : ℝ

structure Cover.Valid (C : Cover) (I : Type) [Fintype I] (c : Config) (m : ℕ) : Prop where
  averaging : Nonempty (Fourier.Averager C.len C.freq (exp (-C.prec)))
  len : (C.len : ℝ) ≤ m
  width_pos : 0 < C.width
  width_le : (C.width : ℝ) ≤ exp ((c.s:ℝ)^110)
  level : C.width ≤ c.n
  rankLen : 4 * (C.len:ℝ) ≤ C.rank * m
  rankFreq : 12 * (C.freq:ℝ) ≤ C.rank * C.width
  rank : Fintype.card I * C.rank ≤ c.rankRatio

namespace Model

variable [Fintype I] [DecidableEq I]

section
variable (M : Model A L c m)

def slotCost (b : ℝ) : ℝ :=
  c.s + ((b + 3*M.t + (17+(c.s:ℝ))*m) + m)

def peelCost (b : ℝ) : ℝ :=
  (c.s:ℝ)*m + (b + 3*M.t + (17+(c.s:ℝ))*m)

structure Criteria [NeZero c.n] (C : Cover) (b : ℝ) : Prop where
  hm : 2 ≤ (m:ℝ)
  ht : 0 < M.t
  goodPrec : 0 ≤ c.goodPrec
  fixed : Fixed A L c.s
  den : Den L M.d
  cover : C.Valid I c m
  dim : Real.log (Fintype.card (Pos I c.n m × Joint B c)) ≤ m
  eval (i : I) : (flow A c i).evalCost ≤ exp m
  nonneg : 0 ≤ b
  factor : (M.factor:ℝ) ≤ exp b
  charge : Thread.loss I (M.slotCost b) m ≤ M.H
  goodCost : (c.s:ℝ) + (9*(c.s:ℝ)*m + 13*(m:ℝ)) + m +
    (c.goodPrec + Thread.loss I ((c.s:ℝ)*2+m) m) ≤ M.t
  localCost : (c.s:ℝ) + (c.s:ℝ)*2 + M.peelCost b + m +
    (c.stepPrec M.H + Thread.loss I (M.slotCost b) m) ≤ C.prec
  lower : c.goodPrec ≤ M.H
  upper : M.H ≤ exp ((c.s:ℝ)^40) * c.goodPrec

omit [Fintype I] in
theorem oneMove_ref (u : M.Param → ℂ) (v : Bool) (a : B) (i : I) :
    M.oneMove refHom u v a i =
      Kernel.actual (flow A c i) c.n m (edge L.ell v i) (M.Q u v a i) := by
  funext j k
  rw [oneMove, Kernel.actual_apply, ref_alpha, twist, map_mul, ref_beta]
  rfl

end

namespace Criteria

variable {M : Model A L c m} [NeZero c.n] {C : Cover} {b : ℝ} (h : M.Criteria C b)
include h

/-! ### Height -/

theorem small_slot (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u)
    (v : Bool) (a : B) (i : I) :
    MatSmall (M.slotCost b) (flat (M.oneMove σ u v a i)) := by
  intro j k
  rw [flat, of_apply, oneMove, Q]
  exact Kernel.small_block _ (by positivity : 0 ≤ (c.s:ℝ)) h.hm (h.eval i)
    (h.fixed.alphaBound σ v i) (by rw [← map_pow, twist_pow]) h.factor
    (fun _ => hu _) _ _ _ _

theorem arch (σ : qbar →+* ℂ) {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) :
    MatSmall M.H (M.world.atPlace σ u v a) := by
  rw [M.atPlace]
  exact (Thread.small h.dim (h.small_slot σ hu v a)).mono h.charge

theorem H_nonneg : 0 ≤ M.H := h.goodPrec.trans h.lower

open Arith in
theorem valid : M.world.Valid where
  P_bound := h.fixed.P
  reader := A.read_mat _
  H_ge := h.lower
  height := by
    refine ⟨_, Emb.light_arch M.H, fun v => v.arch_nonneg h.H_nonneg, (Emb.mean_arch _).le,
      fun v u hu p a => ?_⟩
    unfold Emb.arch
    split
    next he =>
      rcases v with ⟨base,σ⟩
      change base = none at he
      subst base
      exact h.arch _ hu _ _
    next he =>
      have := completedAt.isUltrametricDist he
      exact M.integral _ hu _ _ (fun i => h.den.cleared ..)

/-! ### Good behavior -/

theorem exists_probeParam :
    ∃ u, ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i) :=
  M.exists_Q (M.factor_pos h.den.pos) _ (fun _ _ _ => natDegree_pref _ h.ht)

theorem near_probe {u : M.Param → ℂ}
    (hu : ∀ v a i, M.Q u v a i = expPoly M.t (probeLog A L v a i)) (v : Bool) (a : B) :
    let w := probeWind A v a
    Near (c.moveRank B (Pos I c.n m)) (-c.goodPrec) (M.world.atPlace refHom u v a)
      (M.world.ideal v (path A w) (jump m c.n w)) := by
  dsimp only
  rw [M.ideal, M.atPlace]
  refine (Thread.near (r := 0) (a := (c.s:ℝ)*2 + m) h.dim (by positivity)
    (fun i => Kernel.small_path _ (h.fixed.probeLog_le v a i) (h.eval i))
    (by positivity) h.goodPrec ?_).symm.mono ?_ le_rfl
  · intro i
    rw [zero_mul, M.oneMove_ref, hu]
    exact (Kernel.good_path _ (h.fixed.ell v i) (h.fixed.probeLog_le v a i) h.hm (h.eval i)
      M.t).symm.mono le_rfl (by linarith [h.goodCost])
  · rw [mul_zero, zero_mul, Config.moveRank, Config.rankRatio]
    positivity

theorem good : M.world.Good := by
  obtain ⟨u,hu⟩ := h.exists_probeParam
  refine ⟨probePath A, fun a => jump m c.n (A.probe a), u, h.fixed.probe, h.fixed.probeReads,
    fun a j => M.path_handle _ j, h.near_probe hu false, fun a => ?_⟩
  rw [probePath, path_inv, jump_symm]
  exact h.near_probe hu true a

/-! ### Localization -/

open Kernel

theorem frame_bound (v : Bool) (j : Pos I c.n m) :
    GLBound c.frameBound (frame A (digit C.width) v j) := by
  apply h.fixed.frame
  intro i
  exact le_trans (by exact_mod_cast (abs_digit h.cover.width_pos _).le) h.cover.width_le

theorem local_slot {u : M.Param → ℂ} (hu : UnitBound u) (v : Bool) (a : B) (i : I) :
    ∃ U, coherent (digit C.width) U ∧
      Near (C.rank * Fintype.card (Slot c.n m × Joint B c))
        (-(c.stepPrec M.H + Thread.loss I (M.slotCost b) m))
        (flat (M.oneMove refHom u v a i))
        (flat (localSlot (flow A c i) (edge L.ell v i) (digit C.width) U)) := by
  obtain ⟨w⟩ := h.cover.averaging
  have : NeZero C.width := ⟨h.cover.width_pos.ne'⟩
  rw [M.oneMove_ref]
  have he := h.fixed.ell v i
  refine localization (B := exp (M.peelCost b)) _ w _ _ h.cover.level h.cover.rankLen
    h.cover.rankFreq (fun x hx => ?_) ?_
  · unfold Q
    exact small_peeled he h.factor (fun _ => hu _) (hx.trans h.cover.len)
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.eval i) (by positivity)) (by positivity)).trans ?_
    simp only [← Real.exp_add, Real.exp_le_exp]
    linarith [h.localCost]

theorem localizes : M.world.Localizes := by
  intro u hu
  refine ⟨_, h.frame_bound, fun v a => ?_⟩
  choose U hU hnear using h.local_slot hu v a
  obtain ⟨V,hV,hf⟩ := M.frames v _ U hU
  refine ⟨V, hV, ?_⟩
  erw [hf, M.atPlace]
  refine (Thread.near h.dim (by positivity) (h.small_slot refHom hu v a) ?_ ?_
    hnear).mono (mul_le_mul_of_nonneg_right h.cover.rank (by positivity)) le_rfl
  · have := h.nonneg
    unfold slotCost
    positivity
  · exact mul_nonneg (Real.exp_pos _).le h.H_nonneg

theorem ready : Ready A L M.world where
  period := rfl
  height := h.upper
  valid := h.valid
  good := h.good
  localizes := h.localizes
  remarks := M.remarks

theorem worlds {N : Model A (LogData.zero K I) c m} {b' : ℝ}
    (h' : N.Criteria C b')
    (hpos : (Fintype.card (Pos I c.n m) : ℝ) ≤ exp c.ℓ)
    (hℓ : 0 ≤ c.ℓ)
    (ht : c.stepPrec M.H + 1 + M.t ≤ N.t) :
    HasWorlds A L c := by
  have : NeZero m := by
    have : 2 ≤ m := by exact_mod_cast h.hm
    exact ⟨by omega⟩
  refine ⟨Pos I c.n m, inferInstance, inferInstance, inferInstance, hpos,
    M.world, N.world, h.ready, h'.ready, ?_⟩
  refine M.splits N (t := ⌊c.stepPrec M.H⌋₊ + 1) (Nat.succ_pos _)
    h.ht h'.den.pos ?_ hℓ ?_
  · have hs : 0 ≤ c.stepPrec M.H := mul_nonneg (Real.exp_pos _).le h.H_nonneg
    exact_mod_cast (add_le_add (add_le_add (Nat.floor_le hs) le_rfl) le_rfl).trans ht
  · push_cast
    exact (Nat.lt_floor_add_one _).le

end Criteria
end Model

/-! ### Fixed estimates -/

open Arith Filter

variable (A L)

theorem exists_den [Finite I] : ∃ d, Den L d := by
  obtain ⟨d,hd,-,hd'⟩ := exists_nat_denom
    (Set.finite_range fun x : Bool × I => (alpha L x.1 x.2)⁻¹)
  refine ⟨d, hd, ?_⟩
  intro F _ _ σ v i
  have h := (hd' (v,i)).map σ.toIntAlgHom
  change IsIntegral ℤ (σ (d * (alpha L v i)⁻¹)) at h
  rw [map_mul, map_natCast, map_inv₀] at h
  exact abv_le_one_of_isIntegral (w := NormedField.toAbsoluteValue F)
    (fun x y => IsUltrametricDist.norm_add_le_max x y) h

theorem reads_det : (reads A.reader (probePath A)).det ≠ 0 := by
  let T : Matrix B B ℤ := .of fun a i => A.mat 1 (A.probe a) A.reader i
  change ((Int.castRingHom ℂ).mapMatrix T).det ≠ 0
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.mpr A.probe_det

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm in
private theorem eventually_eval (p : MvPolynomial I ℤ) :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      ‖MvPolynomial.eval b p‖ ≤ exp (s^200) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖p‖,
    eventually_ge_atTop ((p.totalDegree:ℝ) + 1)] with s hs hp hd b hb
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hb' (i : I) : ‖b i‖ ≤ exp (s^110) := by simpa [Int.norm_eq_abs] using hb i
  calc
    _ ≤ ‖p‖ * exp (s^110) ^ p.totalDegree :=
      MvPolynomial.norm_eval_le_pow (Real.one_le_exp (by positivity)) hb' _
    _ ≤ exp (s^110) * exp (s^110) ^ p.totalDegree := by
      rw [← pow_one s] at hp
      gcongr
      exact hp.trans ((pow_le_pow_right₀ hs (by decide : 1 ≤ 110)).trans (by
        exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
    _ ≤ exp (s^200) := by
      rw [mul_comm, ← pow_succ, ← Real.exp_nat_mul, Nat.cast_add_one, Real.exp_le_exp]
      refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hs (by decide)

theorem eventually_frame :
    ∀ᶠ s : ℝ in atTop, ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ exp (s^110)) →
      GLBound (s^200) (path A b) := by
  have h : ∀ᶠ s : ℝ in atTop, ∀ (i j : B) (b : I → ℤ),
      (∀ k, |(b k : ℝ)| ≤ exp (s^110)) → ‖A.mat 1 b i j‖ ≤ exp (s^200) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [eventually_eval (A.mat 1 MvPolynomial.X i j)] with s hs b hb
    simpa [A.map_mat_apply] using hs b hb
  filter_upwards [h] with s hs b hb
  refine ⟨fun i j => hs i j b hb, fun i j => ?_⟩
  rw [path_inv]
  exact hs i j (-b) fun k => by simpa using hb k

theorem eventually_fixed [Finite I] : ∀ᶠ s : ℝ in atTop, Fixed A L s := by
  have he (a : ℝ) : ∀ᶠ s : ℝ in atTop, a ≤ exp s :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hg {F : Type} [CommRing F] [Norm F] (g : GL B F) :
      ∀ᶠ s : ℝ in atTop, GLBound s g := by
    unfold GLBound
    simp only [eventually_and, eventually_all]
    exact ⟨fun _ _ => he _, fun _ _ => he _⟩
  have hm : ∀ᶠ s : ℝ in atTop, MatSmall s (reads A.reader (probePath A))⁻¹ :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => he _
  have hell : ∀ᶠ s : ℝ in atTop, ∀ v i, ‖edge L.ell v i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hl : ∀ᶠ s : ℝ in atTop, ∀ v a i, ‖probeLog A L v a i‖ ≤ s :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => eventually_ge_atTop _
  have ha : ∀ᶠ s : ℝ in atTop, ∀ v i (σ : qbar →+* ℂ), ‖(σ (alpha L v i))⁻¹‖ ≤ exp s := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun i => ?_
    exact (eventually_ge_atTop _).mono fun s hs σ => by
      rw [← map_inv₀]
      exact (norm_map_le _ _).trans (Real.exp_le_exp.mpr hs)
  have hp : ∀ᶠ s : ℝ in atTop, ∀ v, GLBound s (A.gl tatePeriodUnit (vertex L.ell v)) :=
    eventually_all.mpr fun _ => hg _
  have ht : ∀ᶠ s : ℝ in atTop, ∀ a, GLBound s (probePath A a) :=
    eventually_all.mpr fun _ => hg _
  filter_upwards [hm, hell, hl, ha, hp, ht, eventually_frame A] with s hm hell hl ha hp ht hf
  exact ⟨hell, fun σ v i => ha v i σ, hp, ht, hl, ⟨_, hm,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (reads_det A))⟩, hf⟩

/-! ### Two costs -/

open Real (log)

theorem log_scale {n m t r d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {X : ℝ} (hx : 1 ≤ X) (hm : m ≤ t) (ht : 0 < t)
    (hxn : log n ≤ X) (hxd : log d ≤ X) (hxr : log r ≤ X) :
    log (Kernel.scale n m t r d) ≤ 99 * X * t := by
  have hx0 := zero_le_one.trans hx
  have h (j : ℕ) (hj : j ≤ t) : log (binDen n j r) ≤ 16 * X * t := by
    refine (binDen.log_le hn j r).trans ?_
    calc
      _ ≤ 2 * j * X + 7 * j * (X + X) := by gcongr
      _ = 16 * X * j := by ring
      _ ≤ _ := by gcongr
  have p := binDen.pos hn m r
  have q := binDen.pos hn t r
  unfold Kernel.scale
  push_cast
  simp (disch := positivity) only [Real.log_mul, Real.log_pow, Nat.cast_ofNat]
  have hm' : (m:ℝ) * log d ≤ t * X :=
    (mul_le_mul_of_nonneg_left hxd (by positivity)).trans (by gcongr)
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  linarith [h m hm, h t le_rfl, show X ≤ X * t by exact le_mul_of_one_le_right hx0 ht']

theorem log_joint (B : Type) [Fintype B] [DecidableEq B] (c : Config) (hk : 0 < c.k) :
    log (Fintype.card (Joint B c)) ≤
      (3 * Fintype.card B) * (log (200 * Fintype.card B + 1) + log c.k) := by
  have hk' : 1 ≤ (c.k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ log (((c.D B:ℝ)+1)^Fintype.card (B ⊕ B ⊕ B)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast PolyAction.Mon.card_le (B ⊕ B ⊕ B) (c.D B)
    _ ≤ _ := by
      rw [Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
      simp only [Config.D, Fintype.card_sum]
      push_cast
      rw [show (Fintype.card B:ℝ) + (_ + _) = 3 * Fintype.card B by ring]
      gcongr
      rw [add_mul, one_mul]
      gcongr

theorem evalCost_change [DecidableEq I] (i : I) (ℓ : ℝ) :
    (flow A {c with ℓ} i).evalCost = (flow A c i).evalCost := rfl

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
