module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSDefs
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Flags and projections

Hermitian projections onto filtration steps give coordinates realizing the space of
positive flags as a closed subset of a finite-dimensional vector space. In particular
these coordinates give the domain the structure of a locally compact space. In this
file we set up the linear algebra.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}

open Function

/-- Nondegenerate sesquilinear pairing identifies with dual in finite dimensions. -/
lemma sesq_bijective (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hh : h.SeparatingLeft) : Bijective h := by
  have hi : Injective h := by
    refine (injective_iff_map_eq_zero h).2 fun v hv => hh v fun w => ?_
    rw [hv]; rfl
  refine ⟨hi, ?_⟩
  let e := LinearEquiv.ofFinrankEq (V →ₗ[ℂ] ℂ) V Subspace.dual_finrank_eq
  let f := h.comp (e.toLinearMap.comp h)
  have hf : Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 (hi.comp (e.injective.comp hi))
  exact fun v => let ⟨w, hw⟩ := hf v; ⟨e (h w), hw⟩

/-- Space of positive flags. -/
@[ext]
structure Flag (M : Model V) where
  fil : Fil V
  pos : M.Positive fil

/-- Grade sign. -/
def sg (i : ℤ) : ℝ := (-1)^i

lemma sg_step (i : ℤ) : sg (i+1) = -(sg i) := by simp [sg, zpow_add₀]
lemma sg_prev (i : ℤ) : sg (i-1) = -(sg i) := by
  simpa using (congrArg Neg.neg (sg_step (i - 1))).symm

@[simp] lemma sg_mul_self (i : ℤ) : sg i * sg i = 1 := by simp [sg, ← mul_zpow]

lemma sg_eq (i : ℤ) : sg i = 1 ∨ sg i = -1 :=
  mul_self_eq_one_iff.mp (sg_mul_self i)

namespace Model

omit [FiniteDimensional ℂ V] in
lemma ext_right (M : Model V) {x y : V} (h : ∀ v, M.h v x = M.h v y) : x = y := by
  apply sub_eq_zero.mp (M.nondeg _ fun v => _)
  simp [h]

omit [FiniteDimensional ℂ V] in
lemma symm_iff (M : Model V) {u v w x : V} :
    M.h u v = M.h w x ↔ M.h v u = M.h x w := by
  rw [← M.symm.eq v u, ← M.symm.eq x w]
  exact (starRingEnd ℂ).injective.eq_iff

omit [FiniteDimensional ℂ V] in
lemma ext_left (M : Model V) {x y : V} (h : ∀ v, M.h x v = M.h y v) : x = y :=
  M.ext_right fun v => M.symm_iff.mp (h v)

end Model

abbrev Op (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] := V →L[ℂ] V

namespace Flag

variable (F : Flag M)

omit [FiniteDimensional ℂ V] in
lemma disjoint (i : ℤ) : Disjoint (F.fil i) ((F.fil i).orthogonalBilin M.h) := by
  refine Submodule.disjoint_def.mpr fun v hv h => ?_
  by_contra hv0
  have ha := F.pos.pos i v hv hv0 fun w hw => h _ (F.pos.anti (show i ≤ i+1 by omega) hw)
  simp [h _ hv] at ha

lemma compl (i : ℤ) : IsCompl (F.fil i) ((F.fil i).orthogonalBilin M.h) := by
  have sep : (M.h.domRestrict₁₂ (F.fil i) (F.fil i)).SeparatingLeft := by
    intro x hx
    refine Subtype.ext (Submodule.disjoint_def.mp (F.disjoint i) _ x.2 fun v hv => ?_)
    exact M.symm.eq_iff.mp (hx ⟨v,hv⟩)
  refine ⟨F.disjoint _, codisjoint_iff_le_sup.mpr fun v _ => ?_⟩
  obtain ⟨x, hx⟩ := (sesq_bijective _ sep).surjective ((M.h v).domRestrict _)
  refine Submodule.mem_sup.mpr ⟨x, x.2, v-x, fun w hw => ?_, add_sub_cancel ..⟩
  rw [map_sub, sub_eq_zero]
  exact M.symm_iff.mp (DFunLike.congr_fun hx ⟨w,hw⟩).symm

/-- Hermitian projection. -/
def P (i : ℤ) : Op V := (Submodule.projection _ _ (F.compl i)).toContinuousLinearMap

lemma P_mem (i : ℤ) (v : V) : F.P i v ∈ F.fil i := Submodule.projection_apply_mem _ _

variable {i : ℤ}

lemma h_P (v : V) {w : V} (hw : w ∈ F.fil i) :
    M.h w (F.P i v) = M.h w v := by
  symm
  rw [← sub_eq_zero, ← map_sub]
  exact Submodule.sub_projection_mem (F.compl i) v w hw

omit [FiniteDimensional ℂ V] in
lemma eq_of_h {x y : V} (hx : x ∈ F.fil i) (hy : y ∈ F.fil i)
    (h : ∀ w ∈ F.fil i, M.h w x = M.h w y) : x = y :=
  sub_eq_zero.mp (Submodule.disjoint_def.mp (F.disjoint i) _ (sub_mem hx hy) fun w hw => by
    rw [map_sub, h w hw, sub_self])

lemma P_eq {v : V} (hv : v ∈ F.fil i) : F.P i v = v :=
  F.eq_of_h (F.P_mem _ _) hv fun _ hw => F.h_P _ hw

lemma mem_iff (v : V) : v ∈ F.fil i ↔ F.P i v = v :=
  ⟨F.P_eq, fun h => h ▸ F.P_mem i v⟩

lemma P_symm (i : ℤ) (v w : V) :
    M.h (F.P i v) w = M.h v (F.P i w) :=
  (F.h_P w (F.P_mem _ _)).symm.trans (M.symm_iff.mp (F.h_P v (F.P_mem _ _)))

lemma P_mono {j : ℤ} (h : i ≤ j) (v : V) : F.P i (F.P j v) = F.P j v :=
  F.P_eq (F.pos.anti h (F.P_mem _ _))

@[simp] lemma P_P (i : ℤ) (v : V) : F.P i (F.P i v) = F.P i v :=
  F.P_mono le_rfl _

@[simp] lemma P_lo : F.P M.lo = 1 := by
  ext v
  exact F.P_eq (by simp [F.pos.top])

@[simp] lemma P_hi : F.P (M.hi+1) = 0 := by
  ext v
  have := F.P_mem (M.hi+1) v
  rwa [F.pos.bot, Submodule.mem_bot] at this

end Flag

/-- Finite test set containing all grades that can contribute, and all steps that
could move. -/
def Model.steps (M : Model V) : Finset ℤ := Finset.Icc M.lo M.hi

namespace Flag

variable {F G : Flag M} {i : ℤ}

omit [FiniteDimensional ℂ V] in
lemma outside (F G : Flag M) (h : i ∉ M.steps) : F.fil i = G.fil i := by
  rw [Model.steps, Finset.mem_Icc] at h
  rcases le_total i M.lo with hl|hl
  · exact le_antisymm
      ((show F.fil i ≤ G.fil M.lo by simp [G.pos.top]).trans (G.pos.anti hl))
      ((show G.fil i ≤ F.fil M.lo by simp [F.pos.top]).trans (F.pos.anti hl))
  · have hu : M.hi+1 ≤ i := by omega
    exact le_antisymm ((F.pos.anti hu).trans (by simp [F.pos.bot]))
      ((G.pos.anti hu).trans (by simp [G.pos.bot]))

lemma P_eq_P (he : F.fil i = G.fil i) : F.P i = G.P i := by
  ext v
  refine F.eq_of_h (F.P_mem i v) (he.symm ▸ G.P_mem i v) fun w hw => ?_
  rw [F.h_P _ hw, G.h_P _ (he ▸ hw)]

omit [FiniteDimensional ℂ V] in
lemma ext_steps (he : ∀ i ∈ M.steps, F.fil i = G.fil i) : F = G :=
  Flag.ext (funext fun i => if h : i ∈ M.steps then he i h else outside F G h)

lemma P_injective : Injective (P (M := M)) := by
  intro F G he
  apply ext_steps
  intro i _
  ext v
  rw [F.mem_iff, G.mem_iff, he]

variable (F)

def grade (i : ℤ) : Submodule ℂ V := F.fil i ⊓ (F.fil (i+1)).orthogonalBilin M.h

omit [FiniteDimensional ℂ V] in
lemma grade_pos {v : V} (hv : v ∈ F.grade i) (hn : v ≠ 0) :
    0 < sg i * (M.h v v).re :=
  F.pos.pos i v hv.1 hn hv.2

omit [FiniteDimensional ℂ V] in
lemma grade_nonneg {v : V} (hv : v ∈ F.grade i) :
    0 ≤ sg i * (M.h v v).re := by
  rcases eq_or_ne v 0 with rfl | hn
  · simp
  exact (F.grade_pos hv hn).le

def Q (i : ℤ) : Op V := F.P i - F.P (i+1)

lemma Q_mem (i : ℤ) (v : V) : F.Q i v ∈ F.grade i := by
  have h := F.pos.anti (show i ≤ i+1 by omega)
  change F.P i v - F.P (i+1) v ∈ _
  refine ⟨sub_mem (F.P_mem _ _) (h (F.P_mem _ _)), fun w hw => ?_⟩
  rw [map_sub, F.h_P _ (h hw), F.h_P _ hw, sub_self]

lemma h_Q (v : V) {w : V} (hw : w ∈ F.grade i) : M.h w (F.Q i v) = M.h w v := by
  rw [Q, sub_apply, map_sub, F.h_P _ hw.1,
    M.symm.eq_iff.mp (hw.2 _ (F.P_mem _ _)), sub_zero]

lemma h_Q' (v : V) {w : V} (hw : w ∈ F.grade i) : M.h (F.Q i v) w = M.h v w :=
  M.symm_iff.mp (F.h_Q _ hw)

end Flag

lemma tele_Icc {A : Type*} [AddCommGroup A] {a b : ℤ} (h : a ≤ b) (f : ℤ → A) :
    ∑ i ∈ Finset.Icc a b, (f i - f (i+1)) = f a - f (b+1) := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b h ih =>
    have he : Finset.Icc a (b+1) = insert (b+1) (Finset.Icc a b) :=
      by ext; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [he, Finset.sum_insert (by simp), ih, add_comm, sub_add_sub_cancel]

namespace Flag

variable (F : Flag M) {i : ℤ}

lemma sum_Q (v : V) : ∑ i ∈ M.steps, F.Q i v = v := by
  simpa [Model.steps, Q] using tele_Icc M.le (fun i => F.P i v)

lemma P_small (h : i ≤ M.lo) : F.P i = 1 := by
  ext v
  exact F.P_eq (F.pos.anti h (by simp [F.pos.top]))

lemma P_large (h : M.hi < i) : F.P i = 0 := by
  ext v
  have := F.pos.anti (show M.hi + 1 ≤ i by omega) (F.P_mem _ v)
  rwa [F.pos.bot, Submodule.mem_bot] at this

lemma Q_outside (h : i ∉ M.steps) : F.Q i = 0 := by
  rw [Model.steps, Finset.mem_Icc] at h
  unfold Q
  by_cases hl : i < M.lo
  · rw [F.P_small hl.le, F.P_small (by omega), sub_self]
  · have hl' : M.hi < i := by omega
    rw [F.P_large hl', F.P_large (by omega), sub_self]

end Flag

namespace Model

variable (M : Model V)

/-- The polarization as real-bilinear map. -/
def form : V →L[ℝ] V →L[ℝ] ℂ :=
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (M.h x).toContinuousLinearMap.restrictScalars ℝ
    map_add' := by intro x y; ext1; exact DFunLike.congr_fun (M.h.map_add x y) _
    map_smul' := by
      intro t x
      ext1 y
      change M.h (t • x) y = t • M.h x y
      rw [← Complex.coe_smul, M.h.map_smulₛₗ, Complex.conj_ofReal]
      exact Complex.coe_smul _ _
  }

lemma form_apply (x y : V) : M.form x y = M.h x y := rfl

@[fun_prop]
lemma continuous_h {X : Type*} [TopologicalSpace X] {f g : X → V}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => M.h (f x) (g x)) :=
  (M.form.continuous.comp hf).clm_apply hg

end Model

namespace Model

omit [FiniteDimensional ℂ V] in
/-- Positivity upgraded from nonnegativity using nondegeneracy. -/
lemma pos_image (M : Model V) (q : Op V)
    (symm : ∀ x y, M.h (q x) y = M.h x (q y))
    (i : ℤ) (nn : ∀ x, 0 ≤ sg i * (M.h x (q x)).re)
    (x : V) (hx : q x ≠ 0) : 0 < sg i * (M.h x (q x)).re := by
  by_contra! hn
  apply hx
  apply M.nondeg
  have h : (M.h x (q x)).re = 0 := by
    rcases sg_eq i with h|h <;> simpa [h] using le_antisymm hn (nn x)
  suffices H : ∀ v, (M.h v (q x)).re = 0 by
    intro v
    exact Complex.ext (H v) (by simpa using H (Complex.I • v))
  intro v
  have p (t : ℝ) := nn (v + (t:ℂ) • x)
  simp only [map_add, map_smul, LinearMap.add_apply, M.h.map_smulₛₗ, LinearMap.smul_apply,
    Complex.conj_ofReal, smul_eq_mul, ← symm x v, ← M.symm.eq v (q x), Complex.add_re,
    Complex.re_ofReal_mul, Complex.conj_re, h, mul_zero, add_zero] at p
  by_contra hne
  specialize p ((-sg i - (M.h v (q v)).re) / (M.h v (q x)).re)
  rw [div_mul_cancel₀ _ hne] at p
  linarith only [sg_mul_self i, p, nn v]

end Model

namespace Flag

lemma range_P {p : ℤ → Op V} :
    p ∈ Set.range (P (M := M)) ↔
    p M.lo = 1 ∧ p (M.hi+1) = 0 ∧
    (∀ i j, i ≤ j → ∀ v, p i (p j v) = p j v) ∧
    (∀ i v w, M.h (p i v) w = M.h v (p i w)) ∧
    (∀ i v, 0 ≤ sg i * (M.h v (p i v - p (i+1) v)).re) := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.P_lo, F.P_hi, fun _ _ h => F.P_mono h, F.P_symm, fun i v => ?_⟩
    change 0 ≤ sg i * (M.h v (F.Q i v)).re
    rw [← F.h_Q' v (F.Q_mem i v)]
    exact F.grade_nonneg (F.Q_mem i v)
  rintro ⟨lo, hi, mono, symm, nn⟩
  let f : Fil V := fun i => LinearMap.range (p i).toLinearMap
  have hm i v : p i v ∈ f i := ⟨_,rfl⟩
  have he i v (hv : v ∈ f i) : p i v = v := by
    obtain ⟨_,rfl⟩ := hv
    exact mono _ _ le_rfl _
  have hf : M.Positive f := by
    constructor
    · rintro i j hij _ ⟨v,rfl⟩
      exact ⟨_,mono _ _ hij v⟩
    · exact top_unique fun v _ => ⟨v, by simp [lo]⟩
    · refine le_bot_iff.mp ?_
      rintro _ ⟨v,rfl⟩; simp [hi]
    · intro i v hv hn ho
      have hz : p (i+1) v = 0 :=
        M.nondeg _ fun w => by rw [← symm, ho _ (hm _ _)]
      let q := p i - p (i+1)
      have hq x y : M.h (q x) y = M.h x (q y) := by simp [q, symm]
      have he' : q v = v := by rw [show q = _ from rfl, sub_apply, he _ _ hv, hz, sub_zero]
      simpa only [he', sg] using M.pos_image q hq i (nn i) v (he'.trans_ne hn)
  let F : Flag M := ⟨f,hf⟩
  refine ⟨F, ?_⟩
  ext i v
  exact F.eq_of_h (F.P_mem _ _) (hm _ _) fun w hw => by rw [F.h_P _ hw, ← symm, he _ _ hw]

lemma closed_range_P : IsClosed (Set.range (P (M := M))) := by
  change IsClosed {p | p ∈ Set.range (P (M := M))}
  simp_rw [range_P]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  repeat' first | apply IsClosed.inter | refine isClosed_iInter fun _ => ?_
  all_goals first | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

instance : TopologicalSpace (Flag M) := .induced P inferInstance

lemma embedding_P : IsClosedEmbedding (P (M := M)) :=
  ⟨⟨⟨rfl⟩, P_injective⟩, closed_range_P⟩

instance : T2Space (Flag M) := embedding_P.isEmbedding.t2Space

@[fun_prop] lemma continuous_P (i : ℤ) : Continuous (P (M := M) · i) :=
  (continuous_apply i).comp embedding_P.continuous

@[fun_prop] lemma continuous_Q (i : ℤ) : Continuous (Q (M := M) · i) :=
  (continuous_P i).sub (continuous_P _)

lemma eventually_close (F : Flag M) : ∀ᶠ G in 𝓝 F, ∀ i, dist (G.P i) (F.P i) < 1 := by
  have h : ∀ᶠ G in 𝓝 F, ∀ i ∈ M.steps, dist (G.P i) (F.P i) < 1 :=
    (eventually_all_finite M.steps.finite_toSet).mpr fun i _ =>
      (continuous_P i).continuousAt.eventually (Metric.ball_mem_nhds _ zero_lt_one)
  filter_upwards [h] with G hg i
  by_cases hi : i ∈ M.steps
  · exact hg i hi
  · simp [P_eq_P (outside G F hi)]

instance : WeaklyLocallyCompactSpace (Flag M) := by
  constructor
  intro F
  refine ⟨_, embedding_P.isCompact_preimage (isCompact_univ_pi
    (fun i => isCompact_closedBall (F.P i) 1)), ?_⟩
  filter_upwards [F.eventually_close] with G hg
  exact fun i _ => (hg i).le

end Flag

/-! ## Weighted Hodge metric and separation -/

namespace Model

variable (M : Model V)

omit [FiniteDimensional ℂ V]

def cap : ℝ := (M.hi - (M.lo : ℝ) + 3)^2
def weight (i : ℤ) : ℝ := M.cap - ((i : ℝ) - M.lo + 1)^2
def margin : ℝ := 1 / (2 * M.cap)

lemma cap_pos : 0 < M.cap := by
  have h : (M.lo : ℝ) ≤ M.hi := by exact_mod_cast M.le
  exact pow_pos (by linarith) _

lemma margin_pos : 0 < M.margin :=
  one_div_pos.mpr (mul_pos (by norm_num) M.cap_pos)

lemma weight_pos_aux {i : ℤ} (hl : M.lo - 1 ≤ i) (hr : i ≤ M.hi + 1) :
    0 < M.weight i := by
  have hl' : (M.lo : ℝ) - 1 ≤ i := by exact_mod_cast hl
  have hr' : (i : ℝ) ≤ M.hi + 1 := by exact_mod_cast hr
  exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))

lemma weight_pos {i : ℤ} (hi : i ∈ M.steps) : 0 < M.weight i := by
  rw [steps, Finset.mem_Icc] at hi
  exact M.weight_pos_aux (by omega) (by omega)

lemma weight_anti {i j : ℤ} (hi : i ∈ M.steps) (h : i < j) :
    M.weight j < M.weight i := by
  rw [steps, Finset.mem_Icc] at hi
  unfold weight
  have hi' : (M.lo : ℝ) ≤ i := by exact_mod_cast hi.1
  gcongr

lemma concavity (i : ℤ) :
    M.weight (i-1) + 2 * M.weight i + M.weight (i+1)
      ≤ (4 / (1 + M.margin)) * M.weight i := by
  have h := M.margin_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1+M.margin)]
  have h' : 2 * M.cap * M.margin = 1 := by
    rw [margin, one_div, mul_inv_cancel₀ (mul_pos (by norm_num) M.cap_pos).ne']
  unfold weight
  push_cast
  linarith [mul_nonneg h.le (sq_nonneg ((i : ℝ) - M.lo + 1))]

end Model

namespace Flag

variable (F : Flag M)

/-- Variable from one step of the filtration. Can have either sign. -/
def stair (i : ℤ) (v : V) := sg i * (M.h v (F.P i v)).re

/-- Metric contribution from one grade. -/
def mass (i : ℤ) (v : V) := sg i * (M.h v (F.Q i v)).re

/-- Weighted Hodge norm squared. -/
def energy (v : V) := ∑ i ∈ M.steps, M.weight i * F.mass i v

lemma mass_stair (i : ℤ) (v : V) : F.mass i v = F.stair i v + F.stair (i+1) v := by
  simp only [mass, Q, sub_apply, map_sub, Complex.sub_re, stair, sg_step]
  ring

lemma mass_Q (i : ℤ) (v : V) :
    F.mass i v = sg i * (M.h (F.Q i v) (F.Q i v)).re := by
  rw [F.h_Q' v (F.Q_mem i v)]
  rfl

lemma mass_nonneg (i : ℤ) (v : V) : 0 ≤ F.mass i v := by
  rw [F.mass_Q]; exact F.grade_nonneg (F.Q_mem _ _)

lemma mass_pos {i : ℤ} {v : V} (h : F.Q i v ≠ 0) : 0 < F.mass i v := by
  rw [F.mass_Q]; exact F.grade_pos (F.Q_mem _ _) h

lemma mass_outside {i : ℤ} (h : i ∉ M.steps) (v : V) : F.mass i v = 0 := by
  simp [mass, F.Q_outside h]

lemma sum_mass (v : V) :
    ∑ i ∈ M.steps, sg i * F.mass i v = (M.h v v).re := by
  simp [mass, ← mul_assoc, ← Complex.re_sum, ← map_sum, F.sum_Q]

lemma energy_pos {v : V} (hv : v ≠ 0) : 0 < F.energy v := by
  refine Finset.sum_pos' (fun i hi => mul_nonneg (M.weight_pos hi).le (F.mass_nonneg _ _)) ?_
  have hs : ∃ i ∈ M.steps, F.Q i v ≠ 0 := by
    by_contra! h
    exact hv ((F.sum_Q v).symm.trans (Finset.sum_eq_zero h))
  obtain ⟨i,hi,e⟩ := hs
  exact ⟨i,hi,mul_pos (M.weight_pos hi) (F.mass_pos e)⟩

@[simp] lemma energy_zero : F.energy 0 = 0 := by simp [energy, mass]

@[fun_prop]
lemma continuous_energy {X : Type*} [TopologicalSpace X] {f : X → Flag M} {v : X → V}
    (hf : Continuous f) (hv : Continuous v) :
    Continuous (fun x => (f x).energy (v x)) := by
  unfold energy mass
  fun_prop

lemma energy_smul (v : V) (c : ℝ) : F.energy (c • v) = c ^ 2 * F.energy v := by
  simp [energy, mass, Finset.mul_sum, ← M.form_apply, pow_two]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable {F G : Flag M} {i j : ℤ}

lemma injOn_P (h : dist (G.P i) (F.P i) < 1) :
    Set.InjOn (F.P i) (G.fil i) := by
  intro v hv w hw he
  by_contra hn
  rw [dist_eq_norm] at h
  have hd : ‖(G.P i - F.P i) (v-w)‖ < ‖v-w‖ :=
    ((G.P i - F.P i).le_opNorm _).trans_lt (mul_lt_of_lt_one_left
      (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) h)
  rw [sub_apply, G.P_eq (sub_mem (show v ∈ G.fil i from hv) hw), map_sub, he,
    sub_self, sub_zero] at hd
  exact (lt_irrefl _ hd).elim

lemma eq_of_le (h : dist (G.P i) (F.P i) < 1) (he : F.fil i ≤ G.fil i) :
    F.fil i = G.fil i := by
  refine le_antisymm he fun v hv => (F.mem_iff v).mpr ?_
  exact injOn_P h (he (F.P_mem i v)) hv (F.P_P _ _)

lemma mass_of_mem (h : i < j) {v : V} (hv : v ∈ F.fil j) : F.mass i v = 0 := by
  rw [mass_stair, stair, stair, F.P_eq (F.pos.anti h.le hv),
    F.P_eq (F.pos.anti (show i+1 ≤ j by omega) hv), sg_step, neg_mul, add_neg_cancel]

lemma energy_tilt (F : Flag M) (v : V) (c : ℝ) :
    F.energy v - c * (M.h v v).re =
      ∑ i ∈ M.steps, (M.weight i - c * sg i) * F.mass i v := by
  simp [energy, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_mass]

/-- The weighted metric separates nearby flags in the increasing direction. -/
lemma exists_lt_energy (hne : F ≠ G) (hc : ∀ i, dist (G.P i) (F.P i) < 1) :
    ∃ v : V, v ≠ 0 ∧ F.energy v < G.energy v := by
  classical
  let bad := M.steps.filter fun j => F.fil j ≠ G.fil j
  have hbad j : j ∈ bad ↔ F.fil j ≠ G.fil j := by
    rw [show bad = _ from rfl, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => by_contra fun h' => h (outside F G h')
  have hnb : bad.Nonempty := by
    by_contra! h
    exact hne (ext_steps fun i _ => by_contra fun hi => by
      have := (hbad i).mpr hi
      simp [h] at this)
  let j := bad.max' hnb
  have hj : j ∈ bad := bad.max'_mem _
  obtain ⟨hjmem,hjne⟩ := Finset.mem_filter.mp hj
  have he {i} (h : j < i) : F.P i = G.P i :=
    P_eq_P (by_contra fun n => h.not_ge (bad.le_max' i ((hbad i).mpr n)))
  obtain ⟨v,hv,hvg⟩ := Set.not_subset.mp (show ¬ (F.fil j : Set V) ⊆ G.fil j from
    fun h => hjne (eq_of_le (hc _) h))
  change v ∈ F.fil j at hv
  let c := M.weight j * sg j
  have hp {i} (hi : i ∈ M.steps) (h : i < j) : 0 < M.weight i - c * sg i := by
    unfold c
    rcases sg_eq i with e|e <;> rcases sg_eq j with e'|e' <;> rw [e,e'] <;>
      linarith [M.weight_anti hi h, M.weight_pos hjmem]
  change v ∉ G.fil j at hvg
  refine ⟨v, fun e => hvg (e.symm ▸ zero_mem _), ?_⟩
  suffices F.energy v - c * (M.h v v).re < G.energy v - c * (M.h v v).re by linarith
  rw [energy_tilt, energy_tilt]
  apply Finset.sum_lt_sum
  · intro i hi
    rcases lt_trichotomy i j with h | rfl | h
    · exact mul_le_mul_of_nonneg_left (by rw [mass_of_mem h hv]; exact mass_nonneg ..)
        (hp hi h).le
    · simp [c, mul_assoc]
    · simp [mass, Q, he h, he (show j < i+1 by omega)]
  · have : ∃ i ∈ M.steps, G.Q i v ∉ G.fil j := by
      by_contra! h
      apply hvg
      rw [← G.sum_Q v]
      exact Submodule.sum_mem _ h
    obtain ⟨i,hi,h⟩ := this
    have hij : i < j := lt_of_not_ge (fun le => h (G.pos.anti le (G.Q_mem _ _).1))
    refine ⟨i,hi,mul_lt_mul_of_pos_left ?_ (hp hi hij)⟩
    rw [mass_of_mem hij hv]
    exact G.mass_pos (fun e => h (e.symm ▸ zero_mem _))

variable (F)

lemma weighted_bound (v : V) :
    ∑ i ∈ M.steps, M.weight i * (F.mass (i-1) v + 2 * F.mass i v + F.mass (i+1) v)
      ≤ (4 / (1 + M.margin)) * F.energy v := by
  let flux (i : ℤ) := M.weight i * F.mass (i-1) v - M.weight (i-1) * F.mass i v
  calc
    _ ≤ ∑ i ∈ M.steps,
        ((4 / (1 + M.margin)) * (M.weight i * F.mass i v) + (flux i - flux (i+1))) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_right (M.concavity i) (F.mass_nonneg i v)
      unfold flux
      rw [add_sub_cancel_right]
      linarith only [h]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, energy, Model.steps, tele_Icc M.le]
      refine add_le_of_nonpos_right (sub_nonpos.mpr ?_)
      unfold flux
      rw [mass_outside F (show M.lo - 1 ∉ M.steps by simp [Model.steps]),
        mass_outside F (show M.hi + 1 ∉ M.steps by simp [Model.steps])]
      have := M.le
      exact le_trans (sub_nonpos.mpr ((mul_zero _).le.trans
        (mul_nonneg (M.weight_pos_aux le_rfl (by omega)).le (F.mass_nonneg ..))))
        (sub_nonneg.mpr ((mul_zero _).le.trans
        (mul_nonneg (M.weight_pos_aux (by omega) le_rfl).le (F.mass_nonneg ..))))

end Flag

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
