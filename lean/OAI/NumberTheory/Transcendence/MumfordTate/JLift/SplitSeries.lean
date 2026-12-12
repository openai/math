module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.SplitLine
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# A family of sections; main analytic lemma

We take a series in Teichmüller lifts giving a section of O(1).
Compute a pairing with such sections valued in H¹ of O(-1).
We approximate it to arbitrary prescribed accuracy by finite
expansions over Teichmüller classes. The Newton polygon argument
handles the resulting perfected polynomials, giving an initial
solution to vanishing of the pairing and also allowing its lifting
to an exact solution. The main result is `analytic_kernel`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.FF.Split

variable {p : ℕ} [Fact p.Prime]

open Filter Topology IsUltrametricDist
variable (M : Model p)

def piece {k : ℕ} (x : M.F) (i : ZMod k) (n : ℤ) : M.A :=
  ((p : ℚ_[p])^n) • M.teich (fr p (i.val-k*n) x)

def family (k : ℕ) (x : M.F) (i : ZMod k) := ∑' n, piece M x i n

def size {k : ℕ} (r : ℝ) (i : ZMod k) (n : ℤ) : ℝ :=
  (p : ℝ)^(-n) * shift p (i.val-k*n) (r ^ M.r)

lemma shift_one (p : ℕ) (i : ℤ) : shift p i 1 = 1 := Real.one_rpow _

lemma norm_teich_small {x : M.F} (hx : ‖x‖ ≤ 1) : ‖M.teich x‖ = ‖x‖ ^ M.r := by
  rw [M.norm_A, M.hi_teich, M.norm_teich, M.norm_teich, norm_pow, max_eq_left]
  exact Real.rpow_le_rpow (by positivity)
    (pow_le_of_le_one (norm_nonneg _) hx (NeZero.ne p)) M.r_pos.le

variable {k : ℕ} {r s : ℝ}

lemma norm_piece {x : M.F} (hx : ‖x‖ ≤ 1) (i : ZMod k) (n : ℤ) :
    ‖piece M x i n‖ = size M ‖x‖ i n := by
  rw [piece, norm_smul, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg, norm_teich_small,
    norm_fr, shift_rpow _ _ (norm_nonneg _), size]
  rw [norm_fr]
  exact (shift_le p _ (norm_nonneg _) hx).trans_eq (shift_one ..)

lemma size_pos (hr : 0 < r) (i : ZMod k) (n : ℤ) : 0 < size M r i n :=
  mul_pos (zpow_pos (zero_lt_one.trans (prime_one_lt p)) _) (shift_pos _ _ (by positivity))

lemma size_mono (hr : 0 ≤ r) (hrs : r ≤ s) (i : ZMod k) (n : ℤ) :
    size M r i n ≤ size M s i n :=
  mul_le_mul_of_nonneg_left
    (shift_le p _ (by positivity) (Real.rpow_le_rpow hr hrs M.r_pos.le)) (by positivity)

variable [NeZero k]

lemma tendsto_size (hr : 0 < r) (hr1 : r < 1) (i : ZMod k) :
    Tendsto (size M r i) cofinite (𝓝 0) := by
  rw [Int.cofinite_eq, tendsto_sup]
  have h0 (n) := (size_pos M hr i n).le
  constructor
  · have Q : 0 < r ^ M.r := by positivity
    have Q1 := Real.rpow_lt_one hr.le hr1 M.r_pos
    have asymp : Tendsto (fun t : ℝ => t * (r ^ M.r) ^ t) atTop (𝓝 0) := by
      simpa [Real.rpow_def_of_pos Q] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (neg_pos.mpr (Real.log_neg Q Q1))
    have grows : (fun n => -n) ≤ᶠ[atBot] (fun n : ℤ => i.val-k*n) := by
      filter_upwards [eventually_le_atBot 0] with n hn
      nlinarith [NeZero.pos k]
    refine squeeze_zero' (Eventually.of_forall h0) ?_ (asymp.comp ((tendsto_p_top p).comp
      (tendsto_atTop_mono' _ grows tendsto_neg_atBot_atTop)))
    filter_upwards [grows] with n hn
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (prime_one_lt p).le hn)
      (shift_pos p _ Q).le
  · refine squeeze_zero h0 (fun n => ?_) ((tendsto_p_bot p).comp tendsto_neg_atTop_atBot)
    exact (size_mono M hr.le hr1.le i n).trans_eq (by simp [size, shift_one])

variable {M}

omit [NeZero k] in
lemma piece_le (hr : r < 1) {x : M.F} (hx : ‖x‖ ≤ r) (i : ZMod k) (n) :
    ‖piece M x i n‖ ≤ size M r i n := by
  rw [norm_piece M (hx.trans hr.le)]
  exact size_mono M (norm_nonneg _) hx i n

lemma family_sum {x : M.F} (hx : ‖x‖ < 1) (i : ZMod k) :
    HasSum (piece M x i) (family M k x i) := by
  obtain ⟨r, h, hr⟩ := exists_between hx
  have hr0 := (norm_nonneg _).trans_lt h
  exact (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (squeeze_zero_norm (piece_le hr h.le i) (tendsto_size M hr0 hr i))).hasSum

lemma next_val (i : ZMod k) :
    ((i+1).val : ℤ) = i.val + 1 - k * (if i+1 = 0 then 1 else 0) := by
  have hc : ((i.val+1:ℕ) : ZMod k) = i+1 := by simp
  rcases lt_or_eq_of_le (show i.val+1 ≤ k from i.val_lt) with h|h
  · have he := ZMod.val_natCast_of_lt h
    rw [hc] at he
    rw [he, ite_eq_right (fun bad => by simp [bad] at he)]
    simp
  · rw [h, ZMod.natCast_self] at hc
    rw [ite_eq_left hc.symm, ← hc, ZMod.val_zero, mul_one]
    omega

lemma family_section {x : M.F} (hx : ‖x‖ < 1) :
    (standard M k 1).Section (family M k x) := by
  intro i
  let d : ℤ := if i+1 = 0 then 1 else 0
  rw [standard_apply]
  have hi := (Equiv.addLeft d).hasSum_iff.mpr ((family_sum hx i).map _ M.continuous_hi)
  have lo := ((family_sum hx (i+1)).map _ M.continuous_lo).mul_left ((p : M.L)^d)
  refine lo.unique (hi.congr_fun ?_) |>.symm
  intro n
  simp only [Function.comp_apply, Equiv.coe_addLeft, piece, map_smul, p_act]
  rw [M.hi_teich, ← fr_one, ← fr_add, zpow_add₀ (NeZero.ne _), mul_assoc, next_val]
  dsimp only [d]
  ring_nf

lemma family_fr {x : M.F} (hx : ‖x‖ < 1) :
    family M k (fr p k x) = (p : ℚ_[p]) • family M k x := by
  ext i
  rw [Pi.smul_apply]
  have hy : ‖fr p k x‖ < 1 := by
    rw [norm_fr]; exact (shift_lt p k (norm_nonneg _) hx).trans_eq (shift_one ..)
  refine ((Equiv.addLeft 1).hasSum_iff.mpr (family_sum hy i)).unique
    (((family_sum hx i).const_smul _).congr_fun ?_)
  intro n
  simp only [Function.comp_apply, Equiv.coe_addLeft, piece, ← fr_add]
  rw [zpow_add₀ (NeZero.ne _), zpow_one, mul_smul,
    show (i.val : ℤ)-k*(1+n)+k = i.val-k*n by ring]

omit [NeZero k] in
lemma size_injective {x : M.F} (hx : x ≠ 0) (i : ZMod k) :
    Function.Injective (size M ‖x‖ i) := by
  have val (n : ℤ) : ∃ q : ℚ, size M ‖x‖ i n = (p : ℝ)^(-n + (q : ℝ)*M.r) := by
    obtain ⟨q,hq⟩ := M.norm_rat (show fr p (i.val-k*n) x ≠ 0 by simpa)
    refine ⟨q, ?_⟩
    rw [size, ← shift_rpow _ _ (norm_nonneg _), ← norm_fr, hq,
      Real.rpow_add (zero_lt_one.trans (prime_one_lt p)), Real.rpow_mul (by positivity),
      ← Int.cast_neg, Real.rpow_intCast]
  intro m n e
  obtain ⟨q,hq⟩ := val m
  obtain ⟨q',hq'⟩ := val n
  have he := (Real.strictMono_rpow_of_base_gt_one (prime_one_lt p)).injective
    (hq.symm.trans (e.trans hq'))
  by_cases h : q = q'
  · rw [h] at he
    exact_mod_cast neg_inj.mp (add_right_cancel he)
  · exfalso
    apply (M.r_irr.ratCast_mul (sub_ne_zero.mpr h)).ne_rat (m-n)
    push_cast
    linarith

lemma family_lower {x : M.F} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) (i : ZMod k) (n : ℤ) :
    size M ‖x‖ i n ≤ ‖family M k x i‖ := by
  apply ge_of_tendsto (family_sum hx i).norm
  filter_upwards [eventually_finset_mem_atTop n] with s hs
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (size M ‖x‖ i) ⟨n, hs⟩
  rw [norm_sum_focus hm, norm_piece M hx.le]
  · exact hmax n hs
  · rw [norm_piece M hx.le]
    exact size_pos M (norm_pos_iff.mpr hx0) _ _
  · intro j hj hjm
    rw [norm_piece M hx.le, norm_piece M hx.le]
    exact (hmax j hj).lt_of_ne ((size_injective hx0 i).ne hjm)

lemma family_ne {x : M.F} (hx0 : x ≠ 0) (hx : ‖x‖ < 1) :
    family M k x ≠ 0 := by
  have := family_lower hx0 hx (0 : ZMod k) 0
  exact norm_pos_iff.mp ((size_pos M (norm_pos_iff.mpr hx0) _ _).trans_le
    (this.trans (norm_le_pi_norm _ _)))

lemma family_le {x y : M.F} (hy0 : y ≠ 0) (hy : ‖y‖ < 1) (hx : ‖x‖ ≤ ‖y‖) :
    ‖family M k x‖ ≤ ‖family M k y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun i => norm_tsum_le_of_forall_le fun n =>
    (piece_le hy hx i n).trans ((family_lower hy0 hy i n).trans (norm_le_pi_norm _ _))

lemma family_approx (M : Model p) (i : ZMod k) (hr : 0 < r) (hr1 : r < 1)
    {S : Set M.A} (hS : S ∈ 𝓝 0) :
    ∃ s : Finset ℤ, ∀ x : M.F, ‖x‖ ≤ r →
      family M k x i - ∑ n ∈ s, piece M x i n ∈ S := by
  obtain ⟨ε, hε, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  have hf : {n | size M r i n ≤ ε}ᶜ.Finite :=
    (tendsto_size M hr hr1 i).eventually (ge_mem_nhds hε)
  refine ⟨hf.toFinset, fun x hx => sub (mem_closedBall_zero_iff.mpr ?_)⟩
  apply le_of_tendsto ((family_sum (hx.trans_lt hr1) i).sub_const _).norm
  filter_upwards [eventually_ge_atTop hf.toFinset] with s hs
  rw [← Finset.sum_sdiff_eq_sub hs]
  exact norm_sum_le_of_forall_le_of_nonneg hε.le fun n hn =>
    (piece_le hr1 hx i n).trans (by simpa using (Finset.mem_sdiff.mp hn).2)


/-! ### Expansion to a prescribed tolerance -/

variable (M) (h : ℕ)

def monomial (i : ℤ) (a : M.F) (x : M.F) : H M h := theta M h (a * fr p i x)

/-- The expansion given by a perfected polynomial. -/
def expansion (P : AddPoly M.F) : M.F → H M h :=
  P.sum (monomial M h)

def noise (ρ B : ℝ) : AddSubgroup (M.F → H M h) where
  carrier := {f | ∀ x, ‖x‖ ≤ ρ → f x ∈ U M h B}
  zero_mem' := fun _ _ => AddSubgroup.zero_mem _
  add_mem' hf hg := fun x hx => AddSubgroup.add_mem _ (hf x hx) (hg x hx)
  neg_mem' hf := fun x hx => AddSubgroup.neg_mem _ (hf x hx)

variable {M h}

namespace Merge

def stage (S : AddSubgroup (M.F → H M h)) (D : ℝ) (i : ℤ) :
    AddSubgroup (M.F → H M h) :=
  S ⊔ AddSubgroup.closure {f | ∃ j ≤ i, ∃ a : M.F, ‖a‖ ≤ shift p j D ∧ monomial M h j a = f}

variable {S V : AddSubgroup (M.F → H M h)} {D E : ℝ} {i j : ℤ}

lemma stage_generates (hs : S ≤ V)
    (gen : ∀ j ≤ i, ∀ a : M.F, ‖a‖ ≤ shift p j D → monomial M h j a ∈ V) :
    stage S D i ≤ V :=
  sup_le hs (V.closure_le.mpr (by rintro _ ⟨j,hj,a,ha,rfl⟩; exact gen j hj a ha))

lemma stage_base : S ≤ stage S D i := le_sup_left

lemma stage_term (hj : j ≤ i) {a : M.F} (ha : ‖a‖ ≤ shift p j D) :
    monomial M h j a ∈ stage S D i := by
  unfold stage
  exact AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨j,hj,a,ha,rfl⟩)

lemma stage_mono (hD : 1 < D) (hDE : D ≤ E) (hij : i ≤ j) :
    stage S D i ≤ stage S E j :=
  stage_generates stage_base fun _ hi _ ha =>
    stage_term (hi.trans hij) (ha.trans (shift_le _ _ (zero_le_one.trans hD.le) hDE))

def hull (S : AddSubgroup (M.F → H M h)) : AddSubgroup (M.F → H M h) where
  carrier := {f | ∃ D > 1, ∃ i, f ∈ stage S D i}
  zero_mem' := ⟨2, by norm_num, 0, AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨D,hD,i,hf⟩ ⟨E,hE,j,hg⟩
    exact ⟨max D E, hD.trans_le (le_max_left ..), max i j, AddSubgroup.add_mem _
      (stage_mono hD (le_max_left ..) (le_max_left ..) hf)
      (stage_mono hE (le_max_right ..) (le_max_right ..) hg)⟩
  neg_mem' := by rintro f ⟨D,hD,i,hf⟩; exact ⟨D,hD,i,AddSubgroup.neg_mem _ hf⟩

lemma hull_base : S ≤ hull S := fun _ hf => ⟨2, by norm_num, 0, stage_base hf⟩

lemma hull_term (i : ℤ) (a : M.F) : monomial M h i a ∈ hull S := by
  obtain ⟨D,hD⟩ := exists_gt (max 1 (shift p (-i) ‖a‖))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hD
  refine ⟨D,h1,i,stage_term le_rfl ?_⟩
  simpa using (shift_le_iff p (norm_nonneg _) (zero_le_one.trans h1.le)).mp h2.le

def edgeFun (e : ZMod h) (i : ℤ) : M.L →+ (M.F → H M h) where
  toFun c x := edge M e (c * bump M (fr p i x))
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [add_mul]

lemma edgeFun_apply (e : ZMod h) (i : ℤ) (c : M.L) (x : M.F) :
    edgeFun e i c x = edge M e (c * bump M (fr p i x)) := rfl

lemma edgeFun_zero (i : ℤ) (a : M.F) :
    edgeFun 0 i (bump M a) = monomial M h i a := by
  ext; rw [edgeFun_apply, monomial, theta, ← map_mul]

variable [NeZero h] {ρ B : ℝ}

lemma edgeFun_term (e : ZMod h) (i n : ℤ) (a : M.F) :
    edgeFun e i ((p : M.L)^n * bump M a) =
      monomial M h (-h*n + -e.val + i) (fr p (-h*n + -e.val) a) := by
  ext; rw [edgeFun_apply, mul_assoc, ← map_mul, edge_term, monomial, map_mul, fr_add _ _ i]

lemma edgeFun_generated (hr : ρ ≤ 1) (hB : 1 < B) (e : ZMod h) (i : ℤ)
    (hv : noise M h ρ B ≤ V)
    {s : Set M.L} {c : M.L} (hc : c ∈ (AddSubgroup.closure s).topologicalClosure)
    (gen : ∀ y ∈ s, edgeFun e i y ∈ V) :
    edgeFun e i c ∈ V := by
  let K := V.comap (edgeFun e i)
  refine generated_le (K.isClosed_of_isOpen ?_) gen hc
  obtain ⟨ε,hε,sub⟩ := small_mem (M := M) (h := h) hB
  apply K.isOpen_of_mem_nhds (g := 0)
  refine Metric.mem_nhds_iff.mpr ⟨ε,hε,fun y hy => hv (show edgeFun e i y ∈ _ from ?_)⟩
  intro x hx
  rw [edgeFun_apply]
  refine sub _ ((edge_le ..).trans_lt ?_)
  rw [norm_mul, norm_bump, norm_fr]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt (mem_ball_zero_iff.mp hy)
  exact Real.rpow_le_one (shift_nonneg _ _ (norm_nonneg _))
    ((shift_le _ _ (norm_nonneg _) (hx.trans hr)).trans_eq (shift_one ..)) M.r_pos.le

lemma edgeFun_mem (hr : ρ ≤ 1) (hB : 1 < B) (e : ZMod h) (i : ℤ) (c : M.L) :
    edgeFun e i c ∈ hull (noise M h ρ B) := by
  refine edgeFun_generated hr hB e i hull_base (M.approx c) ?_
  rintro _ ⟨-,n,a,rfl⟩
  rw [← bump_apply, edgeFun_term]
  exact hull_term ..

lemma merge_top (hr : ρ ≤ 1) (hB : 1 < B) (hD : 1 < D)
    {a b : M.F} (ha : ‖a‖ ≤ shift p i D) (hb : ‖b‖ ≤ shift p i D) :
    monomial M h i a + monomial M h i b - monomial M h i (a+b) ∈
      stage (noise M h ρ B) D (i-1) := by
  simp only [← edgeFun_zero, ← map_add (edgeFun _ _), ← map_sub (edgeFun _ _)]
  refine edgeFun_generated hr hB _ _ stage_base (M.carry a b) ?_
  rintro _ ⟨n,c,hn,hc,rfl⟩
  rw [← bump_apply, edgeFun_term, ZMod.val_zero, Nat.cast_zero, neg_zero, add_zero]
  refine stage_term (by nlinarith [NeZero.pos h]) ?_
  rw [norm_fr, shift_add _ _ _ (zero_le_one.trans hD.le)]
  exact shift_le _ _ (norm_nonneg _) (hc.trans (max_le ha hb))

omit [NeZero h] in
lemma monomial_zero (i : ℤ) : monomial M h i 0 = 0 := by ext; simp [monomial]

variable {f : M.F → H M h}

lemma split_top (hr : ρ ≤ 1) (hB : 1 < B) (hD : 1 < D)
    (hf : f ∈ stage (noise M h ρ B) D i) :
    ∃ a : M.F, f - monomial M h i a ∈ stage (noise M h ρ B) D (i-1) := by
  let K := disk M.F (shift_nonneg p i (zero_le_one.trans hD.le))
  let V := stage (noise M h ρ B) D (i-1)
  let W := approxRange K V _ (monomial_zero i) fun _ ha _ hb => merge_top hr hB hD ha hb
  have sub : V ≤ W := fun g hg => ⟨0,K.zero_mem,by simpa [monomial_zero]⟩
  suffices stage (noise M h ρ B) D i ≤ W by
    obtain ⟨a,-,ha⟩ := this hf
    exact ⟨a,ha⟩
  refine stage_generates (stage_base.trans sub) fun j hj a ha => ?_
  rcases hj.eq_or_lt with rfl|hji
  · exact ⟨a,ha,by simp⟩
  · exact sub (stage_term (by omega) ha)

omit [NeZero h] in
lemma tiny_stage (hr : ρ ≤ 1) (hB : 1 < B) (hD : 1 < D) :
    ∃ j, stage (noise M h ρ B) D j ≤ noise M h ρ B := by
  obtain ⟨j, hj⟩ := ((tendsto_shift_bot p (zero_lt_one.trans hD)).eventually
    (ge_mem_nhds hB)).exists
  refine ⟨j, stage_generates le_rfl fun i hi a ha x hx => theta_mem ?_⟩
  rw [norm_mul, norm_fr]
  have h1 := (shift_le p i (norm_nonneg _) (hx.trans hr)).trans_eq (shift_one ..)
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans
    (ha.trans ((shift_mono p hD.le hi).trans hj))

omit [NeZero h] in
lemma expansion_insert {P : AddPoly M.F} (hi : P i = 0) (a : M.F) :
    expansion M h (P.update i a) = monomial M h i a + expansion M h P := by
  have he : (P.update i a).erase i = P := by
    ext j; by_cases j = i <;> simp [*]
  rw [expansion, ← Finsupp.add_sum_erase' _ i _ monomial_zero, he]
  simp [expansion]

lemma normalize (hr : ρ ≤ 1) (hB : 1 < B) (hf : f ∈ hull (noise M h ρ B)) :
    ∃ P, f - expansion M h P ∈ noise M h ρ B := by
  obtain ⟨D,hD,t,hf⟩ := hf
  let N := noise M h ρ B
  obtain ⟨j,hj⟩ := tiny_stage (M := M) (h := h) hr hB hD
  have aux (n : ℕ) (g) (hg : g ∈ stage N D (j+n)) :
      ∃ P : AddPoly M.F, (∀ l > j+n, P l = 0) ∧ g - expansion M h P ∈ N := by
    induction n generalizing g with
    | zero =>
      rw [Nat.cast_zero, add_zero] at hg
      exact ⟨0, by simp, by simpa [expansion] using hj hg⟩
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc] at hg ⊢
      obtain ⟨a,ha⟩ := split_top hr hB hD hg
      rw [add_sub_cancel_right] at ha
      obtain ⟨P,hP,hg'⟩ := ih _ ha
      refine ⟨P.update (j+n+1) a, fun l hl => ?_, ?_⟩
      · simpa [hl.ne'] using hP l (by omega)
      · rwa [expansion_insert (hP _ (by omega)), ← sub_sub]
  obtain ⟨P,-,hg⟩ := aux (t-j).toNat f (stage_mono hD le_rfl (by omega) hf)
  exact ⟨P,hg⟩

lemma family_edge_mem (hr : 0 < ρ) (hr1 : ρ < 1) (hB : 1 < B)
    (e : ZMod h) (j : ZMod k) (c : M.L) :
    (fun x => edge M e (c * M.lo (family M k x j))) ∈ hull (noise M h ρ B) := by
  let L (y : M.A) := edge M e (c * M.lo y)
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa [L] using ((edge M e).continuous.comp' ((show Continuous (fun _ : M.A => c)
      from continuous_const).mul M.continuous_lo)).tendsto 0
  obtain ⟨s,hs⟩ := family_approx M j hr hr1 (hL (U_nhds hB))
  let g (n : ℤ) := edgeFun e (j.val-k*n) (c * (p : M.L)^n)
  have hg : ∑ n ∈ s, g n ∈ hull (noise M h ρ B) :=
    AddSubgroup.sum_mem _ (fun n _ => edgeFun_mem hr1.le hB ..)
  rw [← sub_add_cancel (fun x => _) (∑ n ∈ s, g n)]
  refine AddSubgroup.add_mem _ (hull_base ?_) hg
  intro x hx
  have he : L (family M k x j - ∑ n ∈ s, piece M x j n) ∈ U M h B := hs x hx
  simpa [g, edgeFun_apply, L, piece, map_sum, mul_sub, Finset.mul_sum, p_act, bump_apply,
    mul_assoc] using he

end Merge

/-- Edge expressions before taking cohomology. -/
def expression (c : ZMod h → ZMod k → M.L) :
    (ZMod k → M.A) →L[ℚ_[p]] (ZMod h → M.L) where
  toFun x i := ∑ j, c i j * M.lo (x j)
  map_add' x y := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext; simp [Finset.smul_sum]
  cont := by
    exact continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (M.continuous_lo.comp' (continuous_apply j))

def pairing (c : ZMod h → ZMod k → M.L) : (ZMod k → M.A) →L[ℚ_[p]] H M h :=
  (classOf M h).comp (expression c)

variable [NeZero h] {ρ B : ℝ}

lemma pairing_formula (c : ZMod h → ZMod k → M.L) (x) :
    pairing c x = ∑ i, ∑ j, edge M i (c i j * M.lo (x j)) := by
  rw [pairing, ContinuousLinearMap.comp_apply, class_edges]
  simp only [← map_sum]
  rfl

lemma pairing_approx (c : ZMod h → ZMod k → M.L) (hr : 0 < ρ) (hr1 : ρ < 1) (hB : 1 < B) :
    ∃ P, ∀ x, ‖x‖ ≤ ρ →
      pairing c (family M k x) - expansion M h P x ∈ U M h B := by
  have hf : (fun x => pairing c (family M k x)) ∈ Merge.hull (noise M h ρ B) := by
    have e : (fun x => pairing c (family M k x)) =
        ∑ i, ∑ j, (fun x => edge M i (c i j * M.lo (family M k x j))) := by
      ext; simp [pairing_formula]
    rw [e]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.sum_mem _ fun j _ => Merge.family_edge_mem hr hr1 hB ..
  exact Merge.normalize hr1.le hB hf

/-! ### Newton argument -/

section
variable {G : Type*} [AddCommGroup G] {S : AddSubgroup G} {x y z : G}

lemma chain_mem (h1 : x-y ∈ S) (h2 : y-z ∈ S) : x-z ∈ S := by
  simpa using S.add_mem h1 h2

lemma back_mem (h1 : x-y ∈ S) : y-x ∈ S := by simpa using S.neg_mem h1

lemma finish_mem (h1 : x-y ∈ S) (h2 : y ∈ S) : x ∈ S := by simpa using S.add_mem h1 h2
end

def Reads (f : M.F → H M h) (ρ B : ℝ) (P : AddPoly M.F) :=
  ∀ {r C : ℝ}, r ≤ ρ → B ≤ C → P.Bdd p r C →
    ∀ x, ‖x‖ ≤ r → f x - theta M h (P.atX p x) ∈ U M h (shift p (-h) C)

lemma pairing_reads (c : ZMod h → ZMod k → M.L) (hr : 0 < ρ) (hr1 : ρ < 1) (hB : 1 < B) :
    ∃ P, Reads (fun x => pairing c (family M k x)) ρ B P := by
  obtain ⟨P,hP⟩ := pairing_approx c hr hr1 (shift_large p (-h) hB)
  refine ⟨P, fun hr' hC bd x hx =>
    chain_mem (U_mono (shift_le _ _ (zero_le_one.trans hB.le) hC)
      (hP x (hx.trans hr'))) ?_⟩
  rw [expansion, Finsupp.sum, Finset.sum_apply]
  exact theta_sum (hB.le.trans hC) _ (bd.term hx) P.support

variable {C : ℝ} {P : AddPoly M.F} {f : M.F → H M h}

omit [NeZero k] in
lemma reads_diff (hread : Reads f ρ B P)
    (scale : shift p k ρ ≤ ρ)
    (hf : ∀ x, ‖x‖ ≤ ρ → f (fr p k x) = (p : ℚ_[p]) • f x)
    (hBC : B ≤ C) (hC : 1 < C)
    (bd : P.Bdd p ρ (shift p h C)) (bd' : P.Bdd p (shift p k ρ) C)
    {x : M.F} (hx : ‖x‖ ≤ ρ) :
    theta M h (P.atX p (fr p k x) - fr p (-h) (P.atX p x)) ∈ U M h (shift p (-h) C) := by
  have h0 := zero_le_one.trans hC.le
  have big : C ≤ shift p h C :=
    (shift_zero p _).symm.trans_le (shift_mono p hC.le (by omega))
  have hx' : ‖fr p k x‖ ≤ shift p k ρ := by rw [norm_fr]; exact shift_le _ _ (norm_nonneg _) hx
  have hz : ‖fr p (-h) (P.atX p x)‖ ≤ C := by
    rw [norm_fr]
    simpa [← shift_add _ _ _ h0, shift_zero] using shift_le p (-h) (norm_nonneg _) (bd.norm hx)
  refine finish_mem (back_mem (theta_sub hC.le (bd'.norm hx') hz)) ?_
  refine chain_mem (back_mem (hread scale hBC bd' _ hx')) ?_
  rw [hf x hx, ← p_theta, ← smul_sub]
  apply p_mem
  simpa [← shift_add _ _ _ h0, shift_zero] using hread le_rfl (hBC.trans big) bd x hx

lemma reads_onto (hread : Reads f ρ B P)
    (hr : 0 < ρ) (hr1 : ρ < 1) (hB : 1 < B)
    (hf : ∀ x, ‖x‖ ≤ ρ → f (fr p k x) = (p : ℚ_[p]) • f x)
    (w : M.F) (hw : ‖w‖ ≤ shift p k ρ) (hw' : f w ∉ U M h B) :
    ∃ C > 1, ∃ x : M.F, x ≠ 0 ∧ ‖x‖ < 1 ∧ f x ∈ U M h (shift p (-h) C) ∧
      ∀ z ∈ U M h C, ∃ y, ‖y‖ ≤ ‖x‖ ∧ z - f y ∈ U M h (shift p (-h) C) := by
  have scale := (shift_anti p hr hr1.le (Int.natCast_nonneg k)).trans_eq (shift_zero p _)
  have ne : (k : ℤ) ≠ -h := by have := NeZero.pos k; omega
  have growth : ∃ i, B < P.wt p (shift p k ρ) i := by
    by_contra! hsmall
    have bd : P.Bdd p _ _ := hsmall
    exact hw' (finish_mem (U_mono (shrink_le p h hB.le) (hread scale le_rfl bd w hw))
      (theta_mem (bd.norm hw)))
  rcases AddPoly.tropical hr scale (zero_le_one.trans hB.le) ne growth with
    ⟨r,⟨hr0,hr'⟩,C,hBC,bd,hit,x,hx,root⟩|⟨C,hBC,bd,bd',hit⟩
  · have hC := hB.trans hBC
    refine ⟨C,hC,x,norm_pos_iff.mp (hx.symm ▸ hr0),hx.trans_lt (hr'.trans_lt hr1),?_,?_⟩
    · simpa [root] using hread hr' hBC.le bd x hx.le
    · intro z hz
      obtain ⟨a,ha,hza⟩ := represent hC hz
      obtain ⟨y,hy,rfl⟩ := hit a ha
      exact ⟨y, hy.trans_eq hx.symm, chain_mem hza (back_mem (hread hr' hBC.le bd y hy))⟩
  · exfalso
    have hC := hB.trans hBC
    have hw0 : f w ≠ 0 := fun e => hw' (by simp [e])
    refine strict_U hC hw0 (U_le closed_U fun a ha => ?_)
    obtain ⟨x,hx,rfl⟩ := hit a ha
    exact reads_diff hread scale hf hBC.le hC bd bd' hx

/-! ### Lifting -/

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] {D : ℝ}

lemma scale_le {x : V} (hx : ‖x‖ ≤ D) (n : ℕ) :
    ‖((p : ℚ_[p])^n) • x‖ ≤ ‖(p : ℚ_[p])‖^n * D := by
  rw [norm_smul, norm_pow]
  gcongr

lemma scale_lim (x : ℕ → V) (hx : ∀ n, ‖x n‖ ≤ D) :
    Tendsto (fun n => ((p : ℚ_[p])^n) • x n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => scale_le (p := p) (hx n) n) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one
    (p := p))).mul_const D

lemma inv_mem (hC : 0 ≤ C) {z : H M h} (hz : z ∈ U M h (shift p (-h) C)) :
    (p : ℚ_[p])⁻¹ • z ∈ U M h C := by
  apply (p_mem_iff hC).mp
  rwa [smul_inv_smul₀ (NeZero.ne _)]

variable [CompleteSpace V] [IsUltrametricDist V]
    (L : V →L[ℚ_[p]] H M h)

lemma surj_ball (hC : 0 ≤ C)
    (hit : ∀ z ∈ U M h C, ∃ y, ‖y‖ ≤ D ∧ z - L y ∈ U M h (shift p (-h) C))
    (z) (hz : z ∈ U M h C) : ∃ y, ‖y‖ ≤ D ∧ L y = z := by
  choose a ha dif using hit
  let w : ℕ → U M h C := Nat.rec ⟨z,hz⟩ (fun _ b => ⟨_, inv_mem hC (dif b b.property)⟩)
  let x (n) := a (w n).val (w n).property
  have hx (n) : ‖x n‖ ≤ D := ha _ _
  have recu (n) : L (x n) = (w n).val - (p : ℚ_[p]) • (w (n+1)).val := by
    rw [show (w (n+1)).val = (p : ℚ_[p])⁻¹ • ((w n).val - L (x n)) from rfl,
      smul_inv_smul₀ (NeZero.ne _), sub_sub_cancel]
  let y (n) := ((p : ℚ_[p])^n) • x n
  have sum : Summable y :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (by rw [Nat.cofinite_eq_atTop]; exact scale_lim x hx)
  refine ⟨∑' n, y n, norm_tsum_le_of_forall_le ?_, ?_⟩
  · intro n
    exact (scale_le (hx n) n).trans
      (mul_le_of_le_one_left ((norm_nonneg _).trans (hx n))
        (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le))
  apply tendsto_nhds_unique (sum.hasSum.map L L.continuous).tendsto_sum_nat
  simp only [Function.comp_apply, y, map_smul, recu, smul_sub, ← mul_smul, ← pow_succ,
    Finset.sum_range_sub']
  simpa [show (w 0).val = z from rfl] using tendsto_const_nhds (x := z) |>.sub
    (scale_lim (p := p) _ fun n => norm_mem_U hC (w n).property)

lemma kernel_ball (hC : 0 ≤ C) {x : V} (hx : x ≠ 0)
    (hx' : L x ∈ U M h (shift p (-h) C))
    (hit : ∀ z ∈ U M h C, ∃ y, ‖y‖ ≤ ‖x‖ ∧ z - L y ∈ U M h (shift p (-h) C)) :
    ∃ y, y ≠ 0 ∧ L y = 0 := by
  obtain ⟨y,hy,he⟩ := surj_ball L hC hit _ (inv_mem hC hx')
  refine ⟨x - (p : ℚ_[p]) • y, sub_ne_zero.mpr ?_, ?_⟩
  · intro bad
    have hlt := mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) (Padic.norm_p_lt_one (p := p))
    exact hlt.not_ge (calc
      ‖x‖ = ‖(p : ℚ_[p])‖ * ‖y‖ := by rw [bad, norm_smul]
      _ ≤ _ := by gcongr)
  · rw [map_sub, map_smul, he, smul_inv_smul₀ (NeZero.ne _), sub_self]
end

lemma pairing_kernel (c : ZMod h → ZMod k → M.L) :
    ∃ x, x ≠ 0 ∧ (standard M k 1).Section x ∧ pairing c x = 0 := by
  obtain ⟨v,hv0,hv⟩ := NormedField.exists_norm_lt_one M.F
  let f (x) := pairing c (family M k x)
  by_cases e : f v = 0
  · exact ⟨_, family_ne (norm_pos_iff.mp hv0) hv, family_section hv, e⟩
  have scale (x) (hx : ‖x‖ ≤ ‖v‖) : f (fr p k x) = (p : ℚ_[p]) • f x := by
    dsimp [f]
    rw [family_fr (hx.trans_lt hv), map_smul]
  have ne : f (fr p k v) ≠ 0 := by rw [scale v le_rfl]; exact smul_ne_zero (NeZero.ne _) e
  obtain ⟨B,hB,hv'⟩ := separate_U ne
  obtain ⟨P,hP⟩ := pairing_reads c hv0 hv hB
  obtain ⟨C,hC,x,hx0,hx,hx',hit⟩ := reads_onto hP hv0 hv hB scale _ (norm_fr ..).le hv'
  let V := (standard M k 1).delta.ker
  have := (standard M k 1).delta.isClosed_ker
  let s (y : M.F) (hy : ‖y‖ < 1) : V := ⟨_, Line.delta_eq_zero.mpr (family_section hy)⟩
  have sx : s x hx ≠ 0 := fun h => family_ne hx0 hx (congrArg Subtype.val h)
  obtain ⟨z,hz0,hz⟩ := kernel_ball ((pairing c).comp V.subtypeL) (zero_le_one.trans hC.le)
    sx hx' (by
      intro z hz
      obtain ⟨y,hy,hzy⟩ := hit z hz
      exact ⟨s y (hy.trans_lt hx), family_le hx0 hx hy, hzy⟩)
  exact ⟨z.val, fun he => hz0 (Subtype.ext he), Line.delta_eq_zero.mp z.property, hz⟩

/-- Main analytic lemma: a linear expression on sections of O(1), valued in
H¹ of O(-1), has nonzero kernel. The cycles may have different lengths. -/
theorem analytic_kernel (c : ZMod h → ZMod k → M.L) :
    ∃ x, x ≠ 0 ∧ (standard M k 1).Section x ∧ ∃ y : ZMod h → M.A,
      ∀ i, M.hi (y i) - standard M h (-1) i * M.lo (y (i+1)) =
        ∑ j, c i j * M.lo (x j) := by
  obtain ⟨x,hx0,hx,e⟩ := pairing_kernel c
  rw [pairing, ContinuousLinearMap.comp_apply, class_eq_zero] at e
  obtain ⟨y,hy⟩ := e
  exact ⟨x,hx0,hx,y,congrFun hy⟩

end OAI.NumberTheory.Transcendence.FF.Split
