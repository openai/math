module

public import OAI.LinearAlgebra.ComplexConjugation
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RLimit
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Projectors for split monodromy weight filtrations

Weight projectors describe the flag obtained by dilation. The Hodge
metric asymptotics along the dilation ray yield a commutator identity for
the limiting grading operator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Matrix OAI.LinearAlgebra Topology
open Filter hiding map_sup map_inf
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
open Complex (I)

variable {n : Type} [Fintype n] [DecidableEq n]

open ODE

/-! ## Homogeneity for split monodromy gradings -/

namespace SplitMW

variable {N : Mat n} (J : SplitMW N)

/-- Eigenspace. -/
def weightSpace (a : ℤ) := Module.End.eigenspace J.Y.mulVecLin (a : ℂ)

/-- Weight projectors. -/
def weightProjector (a : ℤ) := J.P * diagonal (fun i => if J.w i = a then (1:ℂ) else 0) * J.P⁻¹

def weights : Finset ℤ := Finset.univ.image J.w

variable {a b : ℤ} {x y : n → ℂ}

lemma same_coordinates (h : ∀ i, (J.P⁻¹ *ᵥ x) i = (J.P⁻¹ *ᵥ y) i) : x = y :=
  mulVec_injective_of_isUnit (mat_inv_unit J.unit) (funext h)

lemma mem_weightSpace : x ∈ J.weightSpace a ↔ J.Y *ᵥ x = (a:ℂ) • x := Module.End.mem_eigenspace_iff

lemma mem_weightSpace_iff : x ∈ J.weightSpace a ↔ ∀ i, J.w i ≠ a → (J.P⁻¹ *ᵥ x) i = 0 := by
  rw [mem_weightSpace]
  constructor
  · intro h i ne
    have := J.Y_coordinates x i
    rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
    by_contra hn
    exact ne (by exact_mod_cast mul_right_cancel₀ hn this.symm)
  · intro h
    apply J.same_coordinates
    intro i
    rw [Y_coordinates, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    by_cases e : J.w i = a
    · rw [e]
    · simp [h _ e]

lemma weightSpace_le (a) : J.weightSpace a ≤ mw N a :=
  fun _ hx => J.compat.mpr fun i hi => J.mem_weightSpace_iff.mp hx i hi.ne'

lemma weightProjector_coordinates (a x i) :
    (J.P⁻¹ *ᵥ J.weightProjector a *ᵥ x) i = if J.w i = a then (J.P⁻¹ *ᵥ x) i else 0 := by
  rw [weightProjector, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mat_inv_mul J.unit, one_mul,
    ← mulVec_mulVec, mulVec_diagonal]; split <;> simp

lemma weightProjector_mem (a x) : J.weightProjector a *ᵥ x ∈ J.weightSpace a :=
  J.mem_weightSpace_iff.mpr fun _ ne => by rw [weightProjector_coordinates, ite_eq_right ne]

lemma weightProjector_weightSpace (hx : x ∈ J.weightSpace a) (b) : J.weightProjector b *ᵥ x = if a = b then x else 0 := by
  apply J.same_coordinates
  intro i
  rw [weightProjector_coordinates]
  by_cases e : J.w i = a
  · rw [e]; split
    · rfl
    · simp
  · split_ifs <;> simp [J.mem_weightSpace_iff.mp hx i e]

lemma weightProjector_eq_zero_of_lt (hx : x ∈ mw N a) (hab : a < b) : J.weightProjector b *ᵥ x = 0 := by
  apply J.same_coordinates
  intro i
  rw [weightProjector_coordinates, mulVec_zero, Pi.zero_apply]
  split
  · exact J.compat.mp hx i (by omega)
  · rfl

lemma sub_weightProjector_mem (hx : x ∈ mw N a) : x - J.weightProjector a *ᵥ x ∈ mw N (a-1) :=
  J.compat.mpr fun i hi => by
    rw [mulVec_sub, Pi.sub_apply, weightProjector_coordinates]
    split
    · rw [sub_self]
    · rw [J.compat.mp hx i (by omega), sub_self]

lemma wt_mem (i) : J.w i ∈ J.weights := Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma weightProjector_eq_zero_of_notMem (ha : a ∉ J.weights) (x) : J.weightProjector a *ᵥ x = 0 :=
  J.same_coordinates fun i => by
    rw [weightProjector_coordinates, ite_eq_right (ne_of_mem_of_not_mem (J.wt_mem i) ha), mulVec_zero, Pi.zero_apply]

lemma sum_weightProjector_mulVec (x) : ∑ a ∈ J.weights, J.weightProjector a *ᵥ x = x :=
  J.same_coordinates fun i => by simp [mulVec_sum, weightProjector_coordinates, wt_mem, -mulVec_mulVec]

lemma ext_mulVec_weightSpace {S T : Mat n} (h : ∀ a, ∀ x ∈ J.weightSpace a, S *ᵥ x = T *ᵥ x) : S = T :=
  Matrix.mulVec_injective <| funext fun x => by
    rw [← J.sum_weightProjector_mulVec x, mulVec_sum, mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => h a _ (J.weightProjector_mem _ _)

lemma weightProjector_preserves {S : Submodule ℂ (n → ℂ)} (h : ∀ x ∈ S, J.Y *ᵥ x ∈ S) (hx : x ∈ S)
    (a) : J.weightProjector a *ᵥ x ∈ S := by
  change x ∈ S.comap (J.weightProjector a).mulVecLin
  refine ((J.homogeneous_span h).trans (Submodule.span_le.mpr ?_)) hx
  rintro v ⟨hv,b,hb⟩
  change J.weightProjector a *ᵥ v ∈ S
  rw [weightProjector_weightSpace _ (a := b) (J.mem_weightSpace_iff.mpr fun i hi => by_contra fun hn => hi (hb i hn))]
  split
  · exact hv
  · exact zero_mem _

lemma star_mem_weightSpace (hy : entrywiseConj J.Y = J.Y) (hx : x ∈ J.weightSpace a) : star x ∈ J.weightSpace a :=
  J.mem_weightSpace.mpr (by simpa [star_mulVec_eq_entrywiseConj, hy] using congr_arg star (J.mem_weightSpace.mp hx))

lemma conj_weightProjector (hy : entrywiseConj J.Y = J.Y) (a) : entrywiseConj (J.weightProjector a) = J.weightProjector a :=
  J.ext_mulVec_weightSpace fun _ _ hx => by
    apply star_injective
    rw [J.weightProjector_weightSpace hx, star_mulVec_eq_entrywiseConj, entrywiseConj_entrywiseConj, J.weightProjector_weightSpace (J.star_mem_weightSpace hy hx)]
    split <;> simp

lemma lowers_weightSpace {M : Mat n} (h : ⁅J.Y, M⁆ = (-2:ℂ) • M) (hx : x ∈ J.weightSpace a) :
    M *ᵥ x ∈ J.weightSpace (a - 2) :=
  J.mem_weightSpace.mpr (by
    rw [mulVec_mulVec, sub_eq_iff_eq_add.mp h, add_mulVec, smul_mulVec, ← mulVec_mulVec,
      J.mem_weightSpace.mp hx, mulVec_smul, ← add_smul]
    push_cast
    rw [sub_eq_neg_add])

lemma lowers_weightProjector {M : Mat n} (h : ⁅J.Y, M⁆ = (-2:ℂ) • M) (a) :
    J.weightProjector (a-2) * M = M * J.weightProjector a :=
  J.ext_mulVec_weightSpace fun _ _ hx => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, J.weightProjector_weightSpace hx, J.weightProjector_weightSpace (J.lowers_weightSpace h hx)]
    simp only [sub_left_inj]
    split
    · rfl
    · rw [mulVec_zero]

lemma lowers_mw {M : Mat n} (h : ⁅J.Y, M⁆ = (-2:ℂ) • M) (hx : x ∈ mw N a) :
    M *ᵥ x ∈ mw N (a - 2) := by
  rw [← J.sum_weightProjector_mulVec x, mulVec_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rcases le_or_gt b a with hb | hb
  · exact mw_mono _ (sub_le_sub hb (le_refl 2))
      (J.weightSpace_le _ (J.lowers_weightSpace h (J.weightProjector_mem _ _)))
  · rw [J.weightProjector_eq_zero_of_lt hx hb, mulVec_zero]
    exact zero_mem _

/-- The degree zero part of an operator. -/
def degreeZeroPart (M : Mat n) := ∑ a ∈ J.weights, J.weightProjector a * M * J.weightProjector a

lemma degreeZeroPart_weightSpace (M : Mat n) (hx : x ∈ J.weightSpace a) :
    J.degreeZeroPart M *ᵥ x = J.weightProjector a *ᵥ M *ᵥ x := by
  rw [degreeZeroPart, sum_mulVec, Finset.sum_eq_single a]
  · rw [← mulVec_mulVec, J.weightProjector_weightSpace hx, ite_eq_left rfl, ← mulVec_mulVec]
  · intro b _ ne
    rw [← mulVec_mulVec, J.weightProjector_weightSpace hx, ite_eq_right ne.symm, mulVec_zero]
  · intro ha
    rw [← mulVec_mulVec, J.weightProjector_eq_zero_of_notMem ha, mulVec_zero]

include J in
lemma high : ∃ a, mw N a = ⊤ := by
  obtain ⟨a,ha⟩ := (Set.finite_range J.w).bddAbove
  exact ⟨a, top_unique fun _ _ => J.compat.mpr fun _ hi =>
    False.elim (hi.not_ge (ha (Set.mem_range_self _)))⟩

include J in
lemma low : ∃ a, mw N a = ⊥ := by
  obtain ⟨a,ha⟩ := (Set.finite_range J.w).bddBelow
  exact ⟨a-1, bot_unique fun x hx => show x = 0 from (J.same_coordinates fun i => by
    rw [mulVec_zero, Pi.zero_apply]
    exact J.compat.mp hx i ((sub_one_lt _).trans_le (ha (Set.mem_range_self i))))⟩

lemma dilation_weightSpace (hx : x ∈ J.weightSpace a) (p t) :
    J.dilation p t *ᵥ x = mon (p*a) t • x := by
  apply J.same_coordinates
  intro i
  rw [dilation, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mat_inv_mul J.unit, one_mul,
    ← mulVec_mulVec, scale, mulVec_diagonal, mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases eq : J.w i = a
  · rw [eq]
  · simp [J.mem_weightSpace_iff.mp hx i eq]

lemma dilation_vec {t : ℝ} (ht : 0 < t) (p r x) :
    mon r t • (J.dilation p t *ᵥ x) =
      ∑ b ∈ J.weights, mon (r + p*b) t • (J.weightProjector b *ᵥ x) := by
  nth_rw 1 [← J.sum_weightProjector_mulVec x]
  rw [mulVec_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [J.dilation_weightSpace (J.weightProjector_mem _ _), smul_smul, mon.add ht]

lemma selector (a x) :
    (∑ b ∈ J.weights, if b = a then J.weightProjector b *ᵥ x else 0) = J.weightProjector a *ᵥ x := by
  by_cases h : a ∈ J.weights
  · simp [h]
  · simp [h, J.weightProjector_eq_zero_of_notMem h]

lemma tendsto_dilation_weightProjector (hx : x ∈ mw N a) :
    Growth (a/2) (fun t => J.dilation (1/2) t *ᵥ x) (J.weightProjector a *ᵥ x) := by
  rw [← J.selector]
  refine (tendsto_finsetSum _ (f := fun (b : ℤ) t =>
    mon (-(a/2) + (1/2)*b) t • (J.weightProjector b *ᵥ x)) ?_).congr'
      ((eventually_gt_atTop _).mono fun _ ht => (J.dilation_vec ht ..).symm)
  intro b _
  rcases lt_trichotomy b a with h | rfl | h
  · have : -(a/2) + (1/2)*(b:ℝ) < 0 := by
      have : (b:ℝ) < a := by exact_mod_cast h
      linarith
    simpa [h.ne] using (mon.tendsto this).smul (tendsto_const_nhds (x := J.weightProjector b *ᵥ x))
  · simp [div_eq_inv_mul]
  · simp [h.ne', J.weightProjector_eq_zero_of_lt hx h]

lemma pulled_limit {v : ℝ → n → ℂ} (hv : Tendsto v atTop (𝓝 x))
    {S : Submodule ℂ (n → ℂ)}
    (h : ∀ᶠ t in atTop, (J.dilation (1/2) t)⁻¹ *ᵥ v t ∈ S)
    (hS : mw N (a - 1) ≤ S) :
    J.weightProjector a *ᵥ x ∈ S := by
  obtain ⟨T,hc⟩ := S.exists_isCompl
  let q := T.projection S hc.symm
  have vanish {x} : q x = 0 ↔ x ∈ S := by
    rw [← LinearMap.mem_ker, Submodule.ker_projection]
  have lim : Tendsto (fun t => q (mon (a/2) t • ((J.dilation (1/2) t)⁻¹ *ᵥ v t)))
      atTop (𝓝 (q (J.weightProjector a *ᵥ x))) := by
    rw [← J.selector, map_sum]
    refine (tendsto_finsetSum _ (f := fun (b : ℤ) t =>
      mon (a/2 + -(1/2)*b) t • q (J.weightProjector b *ᵥ v t)) ?_).congr'
      ((eventually_gt_atTop _).mono fun _ ht => by
        dsimp only
        rw [J.inv_dilation ht, J.dilation_vec ht, map_sum]; simp)
    intro b _
    have hl : Tendsto (fun t => q (J.weightProjector b *ᵥ v t)) atTop (𝓝 (q (J.weightProjector b *ᵥ x))) :=
      (q.continuous_of_finiteDimensional.tendsto _).comp (lim_mulVec tendsto_const_nhds hv)
    rcases lt_trichotomy a b with hb | rfl | hb
    · have : a/2 + -(1/2)*(b:ℝ) < 0 := by
        have : (a:ℝ) < b := by exact_mod_cast hb
        linarith
      simpa [hb.ne'] using (mon.tendsto this).smul hl
    · simpa [div_eq_inv_mul] using hl
    · have hz (t) : q (J.weightProjector b *ᵥ v t) = 0 :=
        vanish.mpr <| hS <| mw_mono _ (show b ≤ a-1 by omega)
          (J.weightSpace_le _ (J.weightProjector_mem _ _))
      simp [hb.ne, hz]
  exact vanish.mp <|
    tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds (h.mono fun _ ht =>
      vanish.mpr (S.smul_mem _ ht))

lemma dilation_unit {t : ℝ} (ht : 0 < t) (p) : IsUnit (J.dilation p t) := by
  rw [J.dilation_eq ht]; exact NormedSpace.isUnit_exp _

/-- `G` obtained from `F` by passing to the graded, as seen in splitting `J`. -/
structure AssociatedGradedFlag (F G : Filtration n) : Prop where
  forward (a p x) : x ∈ mw N (a-1) ⊔ (mw N a ⊓ F p) → J.weightProjector a *ᵥ x ∈ G p
  back (a p x) : x ∈ G p → J.weightProjector a *ᵥ x ∈ mw N (a-1) ⊔ (mw N a ⊓ F p)

variable {F G : Filtration n}

lemma associatedGradedFlag {B : Pairing n} {g : Mat n} (hg : IsUnit g)
    {flags : ℝ → Filtration n} (h : FlagLimit B flags (push g G))
    (eq : ∀ᶠ t in atTop, flags t = push g (push (J.dilation (1/2) t) F)) :
    J.AssociatedGradedFlag F G where
  forward a p x hx := by
    obtain ⟨u, hu, v, ⟨hv, hF⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mulVec_add, J.weightProjector_eq_zero_of_lt hu (sub_one_lt _), zero_add,
      ← mulVec_mem_push_iff hg, (h.positive.proj p).mem_iff]
    have lim := lim_mulVec (tendsto_const_nhds (x := g)) (J.tendsto_dilation_weightProjector hv).tendsto
    refine tendsto_nhds_unique_of_eventuallyEq (lim_mulVec (h.proj p) lim) lim ?_
    filter_upwards [eq, h.pos] with t ht hp
    refine (hp.proj p).fix _ ?_
    rw [ht]
    exact mulVec_mem_push _ (Submodule.smul_mem _ _ (mulVec_mem_push _ hF))
  back a p x hx := by
    have lim := lim_mulVec (tendsto_const_nhds (x := g⁻¹))
      (lim_mulVec (h.proj p) (tendsto_const_nhds (x := g *ᵥ x)))
    rw [(h.positive.proj p).fix _ (mulVec_mem_push _ hx), mulVec_mulVec, mat_inv_mul hg,
      one_mulVec] at lim
    rw [inf_comm, ← sup_inf_assoc_of_le _ (mw_mono N (sub_one_lt a).le), inf_comm]
    refine ⟨J.weightSpace_le _ (J.weightProjector_mem _ _), J.pulled_limit lim ?_ le_sup_left⟩
    filter_upwards [eq, h.pos, eventually_gt_atTop 0] with t e hp ht
    apply Submodule.mem_sup_right
    apply (mem_push_iff (J.dilation_unit ht _)).mp
    apply (mem_push_iff hg).mp
    rw [← e]
    exact (hp.proj p).mem _

variable {J} in
lemma AssociatedGradedFlag.weightProjector_mem (h : J.AssociatedGradedFlag F G) {p} (hx : x ∈ G p) (a) : J.weightProjector a *ᵥ x ∈ G p := by
  have := h.forward a p _ (h.back a p x hx)
  rwa [J.weightProjector_weightSpace (J.weightProjector_mem a _), ite_eq_left rfl] at this

open Groups (conjSub mem_conjSub conjSub_conjSub)

variable {J} in
lemma AssociatedGradedFlag.conj (h : J.AssociatedGradedFlag F G) (hy : entrywiseConj J.Y = J.Y)
    (hw : ∀ a, conjSub (mw N a) = mw N a) :
    J.AssociatedGradedFlag (fun p => conjSub (F p)) (fun p => conjSub (G p)) where
  forward a p x hx := by
    rw [mem_conjSub, star_mulVec_eq_entrywiseConj, J.conj_weightProjector hy]
    apply h.forward
    rwa [← mem_conjSub, map_sup conjSub, map_inf conjSub, hw, hw]
  back a p x hx := by
    rw [← conjSub_conjSub (_ ⊔ _), mem_conjSub, map_sup conjSub, map_inf conjSub, hw, hw,
      conjSub_conjSub, star_mulVec_eq_entrywiseConj, J.conj_weightProjector hy]
    exact h.back a p _ hx

end SplitMW

/-! ## Limit of the grading operator

Work with an exact nilpotent orbit, on the ray (1,...,1), given a
total weight splitting (a zoom).

Let d = t^(Y/2) be the dilation and H the Hodge metric along the ray.
The dilated flags tend to a positive-flag limit, hence also giving limits
for their metric and grading operator. We show that the bracket of
the total nilpotent with this limiting grading operator **equals**
the dilation generator Y.

Indeed for x,y homogeneous of weights a,b we can compute asymptotics
of H(x,y) and also of its Euler derivative, at order (a+b)/2, by writing
in terms of the dilated flags. These asymptotics must match up by the
tidy function machinery. The sharp growth bounds on H also show both
coefficients vanish unless a=b.
-/

open scoped ComplexOrder

namespace ODE.Single

variable {N : Mat n} {H A : ℝ → Mat n} (h : Single N H A)
variable {a b : ℤ} {x y : n → ℂ}

include h

lemma coeff (hx : x ∈ mw N a) (hy : y ∈ mw N b) {c : ℂ}
    (g : Growth (a/2 + b/2) (fun t => star x ⬝ᵥ H t *ᵥ y) c) :
    c = 0 ∨ a = b := by
  obtain ⟨_,gx⟩ := h.vec hx
  obtain ⟨_,gy⟩ := h.vec hy
  refine or_iff_not_imp_left.mpr fun ne => ?_
  have hb := g.le ne ((Growth.const x).inner gy)
  have ha := g.le ne ((gx.inner (Growth.const y)).congr (h.pos.mono fun _ hp => by
    dsimp only; rw [adjoint_dot, hp.isHermitian.eq]))
  have : (a:ℝ) = b := by linarith
  exact_mod_cast this

lemma response (hx : x ∈ mw N a) (hy : y ∈ mw N b) {c : ℂ}
    (g : Growth (a/2 + b/2) (fun t => star x ⬝ᵥ H t *ᵥ y) c) :
    Growth (a/2 + b/2) (fun t => star x ⬝ᵥ (H t * velocity N A t) *ᵥ y) (b * c) := by
  let L : Mat n →ₗ[ℂ] ℂ :=
    { toFun := fun M => star x ⬝ᵥ M *ᵥ y
      map_add' := fun _ _ => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ => by rw [smul_mulVec, dotProduct_smul]; rfl }
  have e : ((a/2 + b/2 : ℝ) : ℂ) • c = (b:ℂ) * c := by
    rcases h.coeff hx hy g with rfl | rfl
    · simp
    · rw [add_halves, smul_eq_mul, Complex.ofReal_intCast]
  rw [← e]
  exact (h.tidyH.map L).euler g (h.DH.map (L.toContinuousLinearMap.restrictScalars ℝ))

end ODE.Single

namespace SplitMW

variable {N : Mat n} (J : SplitMW N)

lemma ext_pairing_weightSpace {M T : Mat n}
    (h : ∀ a b, ∀ x ∈ J.weightSpace a, ∀ y ∈ J.weightSpace b,
      star x ⬝ᵥ M *ᵥ y = star x ⬝ᵥ T *ᵥ y) : M = T :=
  ext_dot fun x y => by
    rw [← J.sum_weightProjector_mulVec x, ← J.sum_weightProjector_mulVec y]
    simp only [mulVec_sum, star_sum, sum_dotProduct, dotProduct_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      h _ _ _ (J.weightProjector_mem _ _) _ (J.weightProjector_mem _ _)

variable {a b : ℤ} {x y : n → ℂ}

lemma dilation_growth (hx : x ∈ J.weightSpace a) :
    Growth (a/2) (fun t => J.dilation (1/2) t *ᵥ x) x := by
  simpa only [J.weightProjector_weightSpace hx, ite_true] using J.tendsto_dilation_weightProjector (J.weightSpace_le _ hx)

lemma pair_growth {F G : ℝ → Mat n} {M}
    (hg : Tendsto G atTop (𝓝 M))
    (h : ∀ᶠ t in atTop, (J.dilation (1/2) t)ᴴ * G t * J.dilation (1/2) t = F t)
    (hx : x ∈ J.weightSpace a) (hy : y ∈ J.weightSpace b) :
    Growth (a/2 + b/2) (fun t => star x ⬝ᵥ F t *ᵥ y) (star x ⬝ᵥ M *ᵥ y) := by
  have := (J.dilation_growth hx).inner ((Growth.at_zero.mpr hg).mulVec (J.dilation_growth hy))
  rw [zero_add] at this
  exact this.congr (h.mono fun _ ht => by
    dsimp only; rw [adjoint_dot, mulVec_mulVec, mulVec_mulVec, ht])

end SplitMW

variable {B : Pairing n}

namespace FlagLimit

variable {F : ℝ → Filtration n} {G : Filtration n} (h : FlagLimit B F G)

include h

lemma gr (p : ℤ) : Tendsto (fun t => B.gr (F t) p) atTop (𝓝 (B.gr G p)) :=
  (h.proj _).sub (h.proj _)

lemma A : Tendsto (fun t => B.A (F t)) atTop (𝓝 (B.A G)) :=
  tendsto_finsetSum _ (fun p _ => (h.gr p).const_smul _)

lemma H : Tendsto (fun t => B.H (F t)) atTop (𝓝 (B.H G)) :=
  (tendsto_finsetSum _ (fun p _ => (h.gr p).const_smul _)).const_mul _

end FlagLimit

namespace Orbit.Zoom

variable {r : Type} [Fintype r] {N : r → Mat n}
    (Z : Zoom B N)

lemma comm_total : ⁅Z.J.Y, ∑ i, N i⁆ = (-2:ℂ) • ∑ i, N i := by
  rw [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => Z.comm i

lemma scale_total {t : ℝ} (ht : 0 < t) :
    (∑ i, N i) * Z.scaleMat t = (t:ℂ) • (Z.scaleMat t * ∑ i, N i) := by
  apply (mat_inv_unit (Z.iso ht).isUnit).mul_right_cancel
  rw [mul_assoc, mat_mul_inv (Z.iso ht).isUnit, mul_one, smul_mul_assoc,
    scaleMat, Z.J.dilation_contract ht _ Z.comm_total,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht.ne')]

variable {f : Fr n} {c : ℝ} (h : Orbit B N f c)

lemma pair_H : ∀ᶠ t in atTop,
    (Z.scaleMat t)ᴴ * B.H (Z.point h 1 t).fil * Z.scaleMat t = h.H 1 t := by
  filter_upwards [eventually_gt_atTop 0,
    h.positive (u := 1) (fun _ => zero_lt_one)] with t ht hp
  rw [point, Fr.fil_act, hp.H_push (Z.iso ht)]
  rfl

lemma scale_velocity : ∀ᶠ t in atTop,
    ⁅∑ i, N i, B.A (Z.point h 1 t).fil⁆ * Z.scaleMat t =
      Z.scaleMat t * velocity (∑ i, N i) (h.A 1) t := by
  filter_upwards [eventually_gt_atTop 0,
    h.positive (u := 1) (fun _ => zero_lt_one)] with t ht hp
  have e : B.A (Z.point h 1 t).fil * Z.scaleMat t = Z.scaleMat t * h.A 1 t := by
    rw [point, Fr.fil_act, hp.A_push (Z.iso ht)]; rfl
  rw [Ring.lie_def, sub_mul, mul_assoc, mul_assoc, e, ← mul_assoc,
    Z.scale_total ht, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc (B.A _), e,
    velocity, mul_smul_comm, Ring.lie_def, mul_sub, smul_sub]
  simp only [mul_assoc]

lemma pair_response : ∀ᶠ t in atTop,
    (Z.scaleMat t)ᴴ * (B.H (Z.point h 1 t).fil * ⁅∑ i, N i, B.A (Z.point h 1 t).fil⁆) *
        Z.scaleMat t =
      h.H 1 t * velocity (∑ i, N i) (h.A 1) t := by
  filter_upwards [Z.pair_H h, Z.scale_velocity h] with t h₁ h₂
  rw [← mul_assoc, mul_assoc, h₂, ← mul_assoc, h₁]

lemma bracket_limit {G : Filtration n} (hl : FlagLimit B (fun t => (Z.point h 1 t).fil) G) :
    ⁅∑ i, N i, B.A G⁆ = Z.J.Y := by
  apply hl.positive.posDef.isUnit.mul_left_cancel
  apply Z.J.ext_pairing_weightSpace
  intro a b x hx y hy
  rw [← mulVec_mulVec _ (B.H G) Z.J.Y, Z.J.mem_weightSpace.mp hy, mulVec_smul,
    dotProduct_smul, smul_eq_mul]
  have hs : Single (∑ i, N i) (h.H 1) (h.A 1) := by
    rw [← lin_one]; exact h.single (fun _ => zero_lt_one)
  exact Growth.unique (Z.J.pair_growth
    (hl.H.mul ((hl.A.const_mul _).sub (hl.A.mul_const _))) (Z.pair_response h) hx hy)
    (hs.response (Z.J.weightSpace_le _ hx) (Z.J.weightSpace_le _ hy)
      (Z.J.pair_growth hl.H (Z.pair_H h) hx hy))

end Orbit.Zoom

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
