module

public import OAI.NumberTheory.ShaAV.Seed.Ram.Continuation
import OAI.NumberTheory.ShaAV.Seed.Ram.Intermediate
import OAI.NumberTheory.ShaAV.Seed.Ram.IntegralPoly
import OAI.NumberTheory.ShaFiniteness.Pad.Relative
import OAI.NumberTheory.RankCircuits.Place.Uniformizer

/-!
# Continuation on a uniformizer disc

To control ramification in the construction of auxiliary points, we use
an elementary substitute for detailed analysis of bad reduction.

Given an extension with large relative different at a p-adic place, the
conjugates of any integral element are modeled by an integral polynomial
evaluated on conjugates of a uniformizer. On the disc joining the
uniformizer to a closest conjugate, these polynomials are compatible
with polynomial operations modulo an ideal controlled by the different:
an integral polynomial vanishing on the conjugates is uniformly small
there by the product-of-distances formula.

Thus for a tuple separating the conjugates, we can "continue" it along
this disc, achieving intermediate displacements while preserving all
integral polynomial relations over the base, up to a small error. See
`SAV.exists_continuation` and `SAV.Continuation.eval_le`.
-/

noncomputable section

namespace SAV

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Ram Real

variable {p : Nat.Primes}

namespace Ram

open Polynomial

variable {e : Pad p}
variable {K L : Amb} [NumberField L] {x : ℂ}

lemma stable_norm {y t : ℂ} (ht : ‖e (t - y)‖ < ‖e y‖) :
    ‖e t‖ = ‖e y‖ := by
  rw [map_sub] at ht
  exact cp_norm_eq_of_sub_lt ht

/-- Factor out powers of the uniformizer to arrange exact norm preservation. -/
lemma expand_norm (hx : Uniform L e x)
    {y : ℂ} (hy : y ∈ loc L e) (hyn : ‖e y‖ ≤ 1) (hy0 : y ≠ 0) :
    ∃ P ∈ intPoly e,
      (∀ b : Orbit L e, P.eval (rep b x) = rep b y) ∧
      ∀ t, ‖e (t - x)‖ < ‖e x‖ → ‖e (P.eval t)‖ = ‖e y‖ := by
  have hx0 := rad_pos.trans_eq hx.norm.symm
  have hx1 := hx.norm.trans_lt rad_lt
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near_of_lt_one
    (by simpa using hy0 : 0 < ‖e y‖) hyn hx0 hx1
  let u := y / x ^ n
  have hu : u ∈ loc L e := div_mem hy (pow_mem hx.mem n)
  have he : u * x ^ n = y :=
    div_mul_cancel₀ _ (pow_ne_zero n (by simpa using hx0))
  have hv : ‖e u‖ * ‖e x‖ ^ n = ‖e y‖ := by
    rw [← he, map_mul, map_pow, norm_mul, norm_pow]
  have hul : ‖e x‖ < ‖e u‖ :=
    (mul_lt_mul_iff_left₀ (pow_pos hx0 n)).mp (by rwa [hv, ← pow_succ'])
  have hun : ‖e u‖ ≤ 1 :=
    (mul_le_mul_iff_left₀ (pow_pos hx0 n)).mp (by rwa [hv, one_mul])
  obtain ⟨Q, hQ, hb⟩ := hx.expand hu hun
  refine ⟨Q * X ^ n, mul_mem (mem_intPoly hQ) (pow_mem X_mem_intPoly _), fun b => ?_, fun t ht => ?_⟩
  · rw [eval_mul, eval_pow, eval_X, hb, ← map_pow, ← map_mul, he]
  · rw [eval_mul, eval_pow, eval_X, map_mul, map_pow, norm_mul, norm_pow,
      stable_norm ht, ← hv]
    have h0 := hb 1
    rw [rep_one hx.mem, rep_one hu] at h0
    have h := intPoly_lip (mem_intPoly hQ) ((stable_norm ht).trans_le hx1.le) hx1.le
    rw [h0] at h
    rw [stable_norm (h.trans_lt (ht.trans hul))]

variable (h : stab L e ≤ stab K e)

/-- Models of integral elements by polynomials, valid on the fiber of conjugates. -/
structure Model (h : stab L e ≤ stab K e) (x z : ℂ) (P : ℂ[X]) : Prop where
  mem : z ∈ loc L e
  bound : ‖e z‖ ≤ 1
  integral : P ∈ intPoly e
  eval : ∀ b ∈ fiber h 1, P.eval (rep b x) = rep b z

lemma one_mem_fiber : 1 ∈ fiber h 1 := (mem_fiber h).mpr (restrict_one h)

lemma rep_fixes {b} (hb : b ∈ fiber h 1) : Fixes (rep b) K :=
  show b.out ∈ stab K e from mk_eq_one.mp ((mem_fiber h).mp hb)

variable {h} {z : ℂ} {P : ℂ[X]}

lemma Model.eq (hm : Model h x z P) (hx : Uniform L e x) : P.eval x = z := by
  have hh := hm.eval 1 (one_mem_fiber h)
  rwa [rep_one hx.mem, rep_one hm.mem] at hh

lemma model_C (hKL : K ≤ L) (hz : z ∈ loc K e) (hn : ‖e z‖ ≤ 1) : Model h x z (C z) := by
  refine ⟨loc_mono hKL hz, hn, C_mem_intPoly hn, fun b hb => ?_⟩
  rw [eval_C]
  exact (mem_loc.mp hz b.out (rep_fixes h hb)).symm

/-- Pairs of an element and the evaluation of one of its models at `t`. -/
def graph (h : stab L e ≤ stab K e) (x t : ℂ) : Subring (ℂ × ℂ) where
  carrier := {z | ∃ P, Model h x z.1 P ∧ P.eval t = z.2}
  zero_mem' := ⟨0, ⟨zero_mem _, by simp, zero_mem _, by simp⟩, by simp⟩
  one_mem' := ⟨1, ⟨one_mem _, by simp, one_mem _, by simp⟩, by simp⟩
  add_mem' := by
    rintro z w ⟨P, hp, hep⟩ ⟨Q, hq, heq⟩
    refine ⟨P + Q, ⟨add_mem hp.mem hq.mem, ?_, add_mem hp.integral hq.integral, ?_⟩,
      by rw [eval_add, hep, heq]; rfl⟩
    · rw [Prod.fst_add, map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hp.bound hq.bound)
    · intro b hb
      rw [eval_add, hp.eval _ hb, hq.eval _ hb, Prod.fst_add, map_add]
  mul_mem' := by
    rintro z w ⟨P, hp, hep⟩ ⟨Q, hq, heq⟩
    refine ⟨P * Q, ⟨mul_mem hp.mem hq.mem, ?_, mul_mem hp.integral hq.integral, ?_⟩,
      by rw [eval_mul, hep, heq]; rfl⟩
    · rw [Prod.fst_mul, map_mul, norm_mul]
      exact mul_le_one₀ hp.bound (norm_nonneg _) hq.bound
    · intro b hb
      rw [eval_mul, hp.eval _ hb, hq.eval _ hb, Prod.fst_mul, map_mul]
  neg_mem' := by
    rintro z ⟨P, hp, hep⟩
    refine ⟨-P, ⟨neg_mem hp.mem, ?_, neg_mem hp.integral, ?_⟩, by rw [eval_neg, hep]; rfl⟩
    · rw [Prod.fst_neg, map_neg, norm_neg]
      exact hp.bound
    · intro b hb
      rw [eval_neg, hp.eval _ hb, Prod.fst_neg, map_neg]

/-- We select a polynomial for each z (constant when possible or
when z is outside the valuation ring). This enables extension to
all of ℂ. On the open disc of radius the norm of the uniformizer,
evaluation preserves the norm and residue. -/
structure Selected (h : stab L e ≤ stab K e) (x z : ℂ) (P : ℂ[X]) : Prop where
  model : z ∈ loc L e → ‖e z‖ ≤ 1 → Model h x z P
  fixes : z ∈ loc K e → P = C z
  norm : ∀ t, ‖e (t - x)‖ < ‖e x‖ → ‖e (P.eval t)‖ = ‖e z‖
  residue : ∀ t, ‖e (t - x)‖ < ‖e x‖ → ‖e (P.eval t - z)‖ < 1

variable (h)

lemma selected (hKL : K ≤ L) (hx : Uniform L e x) (z : ℂ) :
    ∃ P, Selected h x z P := by
  by_cases hz : z ∈ loc L e ∧ ‖e z‖ ≤ 1 ∧ z ∉ loc K e
  · obtain ⟨P, hi, he, hn⟩ := expand_norm hx hz.1 hz.2.1
      (by rintro rfl; exact hz.2.2 (zero_mem _))
    have hm : Model h x z P := ⟨hz.1, hz.2.1, hi, fun b _ => he b⟩
    refine ⟨P, fun _ _ => hm, fun hk => (hz.2.2 hk).elim, hn, fun t ht => ?_⟩
    have hx1 := hx.norm.trans_lt rad_lt
    rw [← hm.eq hx]
    exact (intPoly_lip hi ((stable_norm ht).trans_le hx1.le) hx1.le).trans_lt (ht.trans hx1)
  refine ⟨C z, fun hm hi => model_C hKL ?_ hi, fun _ => rfl, by simp, by simp⟩
  by_contra hk
  exact hz ⟨hm, hi, hk⟩

variable [NumberField K] {t : ℂ}

/-- On the disc joining closest conjugates, a polynomial vanishing on
the fiber is small by the product-of-distances formula. -/
lemma vanishing_bound (hx : Uniform L e x)
    (ht : ‖e (t - x)‖ < ‖e x‖)
    (hd : ∀ b ∈ fiber h 1, b ≠ 1 → ‖e (t - x)‖ ≤ ‖e (x - rep b x)‖)
    (hi : P ∈ intPoly e)
    (hp : ∀ b ∈ fiber h 1, P.eval (rep b x) = 0) :
    ‖e (P.eval t)‖ ≤ exp (localDiff K e - localDiff L e) := by
  have hx1 := hx.norm.trans_lt rad_lt
  refine (intPoly_bound_roots hi ((stable_norm ht).trans_le hx1.le) _
    (fun b => rep b x) hx.inj (fun b => (rep_norm b hx.mem).trans_le hx1.le) hp).trans ?_
  rw [localDiff_tower h, ← sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun b hb => ?_)
  by_cases hb' : b = 1
  · rw [hb', rep_one hx.mem, cost_one, neg_zero, exp_zero]
    exact (ht.trans hx1).le
  rw [hx.cost b, neg_neg, exp_log (hx.sep_pos hb'), ← map_sub]
  exact (triangle t x _).trans (max_le (hd b hb hb') le_rfl)

lemma continued (hKL : K ≤ L) (hx : Uniform L e x) {ε : ℝ}
    (he : exp (localDiff K e - localDiff L e) ≤ ε)
    {f : ℂ → ℂ[X]} (hf : ∀ z, Selected h x z (f z))
    (ht : ‖e (t - x)‖ < ‖e x‖)
    (hd : ∀ b ∈ fiber h 1, b ≠ 1 → ‖e (t - x)‖ ≤ ‖e (x - rep b x)‖) :
    Continuation K L e ε (fun z => (f z).eval t) where
  fixes {z} hz := by rw [(hf z).fixes hz, eval_C]
  norm z := (hf z).norm t ht
  residue {z} _ := (hf z).residue t ht
  compatible := by
    refine ⟨graph h x t,
      fun z hz hn => ⟨C z, model_C hKL hz hn, eval_C⟩,
      fun z hz hn => ⟨f z, (hf z).model hz hn, rfl⟩, ?_⟩
    intro z y hzy
    change ∃ P, Model h x z P ∧ P.eval t = y at hzy
    obtain ⟨P, hp, rfl⟩ := hzy
    have hm := (hf z).model hp.mem hp.bound
    rw [← eval_sub]
    refine (vanishing_bound h hx ht hd (sub_mem hp.integral hm.integral)
      (fun b hb => ?_)).trans he
    rw [eval_sub, hp.eval b hb, hm.eval b hb, sub_self]

lemma closest (hd : localDiff K e < localDiff L e) (x : ℂ) :
    ∃ b ∈ fiber h 1, b ≠ 1 ∧
      ∀ c ∈ fiber h 1, c ≠ 1 → ‖e (rep b x - x)‖ ≤ ‖e (x - rep c x)‖ := by
  classical
  have hne : ((fiber h 1).erase 1).Nonempty := by
    rw [localDiff_tower h, ← Finset.add_sum_erase _ _ (one_mem_fiber h), cost_one] at hd
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hd
    simp at hd
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image _ (fun c => ‖e (x - rep c x)‖) hne
  refine ⟨b, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1, fun c hc hc' => ?_⟩
  rw [swap]
  exact hm c (Finset.mem_erase.mpr ⟨hc', hc⟩)

end Ram

open SAV.Ram Polynomial

/-- If the relative different is too large and the tuple `y` separates
the local conjugates, there is an approximate continuation that moves
`y` by an intermediate amount. -/
public theorem exists_continuation {K L : Amb} [NumberField K] [NumberField L]
    {e : Pad p} (hKL : K ≤ L) {r s ε : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hε : 0 < ε) (hε' : ε ≤ 1)
    (hd : localDiff K e - log ε < localDiff L e)
    {ι : Type*} [Finite ι] {y : ι → ℂ}
    (hy : ∀ i, y i ∈ L ⊔ ur e) (hyn : ∀ i, ‖e (y i)‖ ≤ 1)
    (hsep : ∀ g ∈ inertia e, Fixes g K →
      (∀ i, ‖e (g (y i) - y i)‖ ≤ s) → Fixes g L) :
    ∃ φ, Continuation K L e ε φ ∧
      (∀ i, ‖e (φ (y i) - y i)‖ ≤ s) ∧ ∃ i, r < ‖e (φ (y i) - y i)‖ := by
  have h : stab L e ≤ stab K e := stab_anti hKL
  have he : exp (localDiff K e - localDiff L e) ≤ ε := by
    rw [← le_log_iff_exp_le hε]
    linarith
  obtain ⟨u, hx⟩ := exists_uniform L e
  let x : ℂ := u
  change Uniform L e x at hx
  choose f hf using selected h hKL hx
  have hm i := (hf (y i)).model (hy i) (hyn i)
  obtain ⟨b, hb, hb', hmin⟩ := closest h
    (by linarith only [hd, log_nonpos hε.le hε']) x
  let Q i := f (y i) - C (y i)
  have hxQ i : (Q i).eval x = 0 := by rw [eval_sub, (hm i).eq hx, eval_C, sub_self]
  have hbQ : ∃ i, s < ‖e ((Q i).eval (rep b x))‖ := by
    by_contra! hn
    have hg : Fixes (rep b) L := by
      refine hsep (rep b) b.out.property (rep_fixes h hb) (fun i => ?_)
      simpa only [Q, eval_sub, eval_C, (hm i).eval b hb] using hn i
    have hg' : b.out ∈ stab L e := hg
    exact hb' ((mk_out b).symm.trans (mk_eq_one.mpr hg'))
  obtain ⟨t, ht, hmove⟩ := intermediate Q hr hrs hxQ hbQ
  have hbx : ‖e (rep b x - x)‖ ≤ ‖e x‖ := by
    simpa [rep_norm b hx.mem] using triangle (e := e) (rep b x) 0 x
  refine ⟨_, continued h hKL hx he hf (ht.trans_le hbx)
    (fun c hc hc' => ht.le.trans (hmin c hc hc')), ?_⟩
  simpa only [Q, eval_sub, eval_C] using hmove

end SAV
