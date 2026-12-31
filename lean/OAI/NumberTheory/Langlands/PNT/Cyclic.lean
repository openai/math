module

public import OAI.NumberTheory.Langlands.PNT.ClassQuotient.Fourier
public import OAI.NumberTheory.Langlands.PNT.Down
public import OAI.NumberTheory.Langlands.PNT.PNTChebotarev
public import Mathlib.FieldTheory.Galois.Abelian
import OAI.NumberTheory.Langlands.FinPlace.FrobRestrict

/-!
# Cyclic reduction of Chebotarev

Take intermediate E, with g in the abelian Gal(K/E). Push a Fourier
sample on this group (via class field theory for E) down to F. At
degree one unramified v the result, normalized, is exactly the
element weight for g. We count with local degree factors, so we do not
need E to be specifically the fixed field of g in this computation.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT

open Finset _root_.NumberField Module
open scoped Classical IsMulCommutative

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra E K] [Algebra F E] [IsScalarTower F E K]
  [IsGalois F K]
  {v : FinPlace F} {u : FinPlace E} {w : FinPlace K}

private abbrev ef (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (w : FinPlace K) : ℕ := w.ramIdx F * w.inertiaDeg F

omit [IsGalois F K] in
private theorem tower (hu : u.restrict (algebraMap F E) = v)
    (hw : w.restrict (algebraMap E K) = u) :
    w.restrict (algebraMap F K) = v := by
  rw [IsScalarTower.algebraMap_eq F E K, FinPlace.restrict_comp, hw, hu]

open Polynomial in
private theorem residue_le (u : FinPlace E) {n : ℕ} (hn : 1 < n)
    (h : ∀ x : 𝓞 E, x - x^n ∈ u.asIdeal) : u.q ≤ n := by
  by_contra! hlt
  let f : Polynomial (𝓞 E ⧸ u.asIdeal) := X^n - X
  have hd : f.natDegree = n :=
    (natDegree_sub_eq_left_of_natDegree_lt (by simpa using hn)).trans (natDegree_X_pow ..)
  have hz : f = 0 := by
    apply f.eq_zero_of_forall_eval_zero_of_natDegree_lt_card
    · intro z
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      unfold f
      rw [eval_sub, eval_pow, eval_X, sub_eq_zero, eq_comm, ← sub_eq_zero,
        ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact h x
    · rw [hd]
      rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hlt
      exact (Nat.cast_lt.mpr hlt).trans_le (Cardinal.natCast_toNat_le _)
  rw [hz,natDegree_zero] at hd
  omega

private theorem q_eq_of_frob (hu : u.restrict (algebraMap F E) = v)
    (hw : w.restrict (algebraMap E K) = u) {a : Gal(K/E)}
    (he : w.arFrob F = a.restrictScalars F) : u.q = v.q := by
  refine le_antisymm (residue_le u v.one_lt_q ?_) (q_le hu)
  intro x
  rw [← hw, FinPlace.mem_restrict, map_sub, map_pow]
  let y := RingOfIntegers.mapRingHom (algebraMap E K) x
  have hy : w.arFrob F • y = y := by
    rw [he]
    exact Subtype.ext (a.commutes x)
  simpa only [hy] using FinPlace.arFrob_mod (tower hu hw) y

/-- Element weight via summation over K with local multiplicities. -/
theorem count_element (g : Gal(K/F)) (v : FinPlace F) :
    finrank F K * elementWeight g v =
      ∑ w ∈ v.over (algebraMap F K), if w.arFrob F = g then
        ((w.ramIdx F * w.inertiaDeg F : ℕ) : ℝ) else 0 := by
  rw [elementWeight, mul_div_assoc', mul_sum, sum_div]
  refine sum_congr rfl fun w hw => ?_
  split
  · have hz : finrank F K = (v.over (algebraMap F K)).card * ef F K w := by
      rw [← sum_ef K v, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun w' hw' => ?_
      obtain ⟨σ,rfl⟩ := FinPlace.exists_smul_eq
        (((w.mem_over ..).mp hw).trans ((w'.mem_over ..).mp hw').symm)
      simp [ef]
    rw [mul_one, hz, Nat.cast_mul, mul_div_cancel_left₀]
    exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨w,hw⟩).ne'
  · simp

namespace ClassQuotient

variable [IsAbelianGalois E K] (P : ClassQuotient E Gal(K/E)) (a : Gal(K/E))

/-- Matching Frobenius at places unramified in K. -/
def Frobenius : Prop :=
  ∀ u : FinPlace E, u.Unram K → P.Unram u ∧
    ∀ w : FinPlace K, w.restrict (algebraMap E K) = u → P.image u = w.arFrob E

@[expose] def low (u : FinPlace E) : ℝ :=
  if u.q = u.p.val then P.sample a u else 0

private theorem fiber (h : P.Frobenius) (hv : v.Unram K) (hq : v.q = v.p.val)
    (hu : u.restrict (algebraMap F E) = v) :
    (∑ w ∈ u.over (algebraMap E K), if w.arFrob F = a.restrictScalars F then
      (ef F K w : ℝ) else 0) = P.low a u := by
  have hp : u.p.val = v.q := by
    rw [hq, ← hu, FinPlace.p_restrict]
  rw [low,hp]
  by_cases he : u.q = v.q
  · have he' : u.inertiaDeg F = 1 := by
      apply (pow_right_strictMono₀ v.one_lt_q).injective
      dsimp only
      rw [FinPlace.q_pow_inertiaDeg hu, he, pow_one]
    have un : u.Unram K := by
      intro w hw
      have hx := hv w (tower hu hw)
      rw [FinPlace.ramIdx_tower F hw, mul_eq_one] at hx
      exact hx.2
    rw [ite_eq_left he, P.sample_eq _ _ (h u un).1,
      IsGalois.card_aut_eq_finrank, ← sum_ef K u, Nat.cast_sum]
    conv_rhs => rw [← sum_const_zero (s := u.over (algebraMap E K)), ← sum_ite_irrel]
    refine sum_congr rfl fun w hw => ?_
    have hw' := (w.mem_over ..).mp hw
    have hwv := tower hu hw'
    have heq : w.arFrob F = (w.arFrob E).restrictScalars F := by
      symm
      refine FinPlace.arFrob_unique (hv w hwv) ((FinPlace.isArithFrobAt_iff hwv).mpr ?_)
      intro x
      rw [← he]
      exact FinPlace.arFrob_mod hw' x
    simp only [heq, (h u un).2 w hw', (AlgEquiv.restrictScalars_injective F).eq_iff, ef,
      hv w hwv, un w hw', FinPlace.inertiaDeg_tower F hw', he', one_mul]
  · rw [ite_eq_right he]
    refine sum_eq_zero fun w hw => ite_eq_right ?_
    exact fun e => he (q_eq_of_frob hu ((w.mem_over ..).mp hw) e)

theorem down_low (h : P.Frobenius) (hv : v.Unram K) (hq : v.q = v.p.val) :
    down F (P.low a) v = finrank F K * elementWeight (a.restrictScalars F) v := by
  rw [count_element, ← sum_fiberwise_of_maps_to (t := v.over (algebraMap F E))
    (g := fun w => w.restrict (algebraMap E K)) _]
  · refine sum_congr rfl fun u hu => ?_
    have hue := (u.mem_over ..).mp hu
    rw [← P.fiber a h hv hq hue]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext w
    rw [FinPlace.mem_over, mem_filter, FinPlace.mem_over]
    exact (and_iff_right_of_imp (tower hue)).symm
  · intro w hw
    rw [FinPlace.mem_over] at hw ⊢
    rwa [← FinPlace.restrict_comp, ← IsScalarTower.algebraMap_eq]

variable (F)

/-- Model obtained from the abelian character sample. -/
@[expose] def projected (v : FinPlace F) : ℝ :=
  (finrank F K : ℝ)⁻¹ * down F (P.low a) v

theorem projected_model (h : P.Frobenius) :
    ElementModel ∅ (a.restrictScalars F) (P.projected F a) := by
  have hp : 0 < (finrank F K : ℝ) := Nat.cast_pos.mpr finrank_pos
  constructor
  · intro v
    refine mul_nonneg (by positivity) (sum_nonneg fun u _ => ?_)
    unfold low
    split
    · exact P.sample_nonneg ..
    · exact le_rfl
  · intro v
    rw [projected, inv_mul_le_iff₀ hp, mul_one]
    refine (sum_le_card_nsmul _ _ (Nat.card Gal(K/E) : ℝ) ?_).trans ?_
    · intro u _
      unfold low
      split
      · exact P.sample_le ..
      · positivity
    · rw [nsmul_eq_mul, IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank F E K]
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (over_card_le E v)) (by positivity)
  · intro v hq hv _
    rw [projected, P.down_low a h hv hq, inv_mul_cancel_left₀ hp.ne']

omit [IsGalois F K] [IsScalarTower F E K] in
theorem theta_projected (X : ℝ) :
    (ideals F).theta (P.projected F a) X =
      (finrank F K : ℝ)⁻¹ * (ideals E).theta (P.low a) X := by
  rw [← theta_down F (P.low a), Size.theta, Size.theta, mul_sum]
  · simp only [smul_eq_mul, projected, mul_left_comm]
  · intro w
    contrapose!
    exact fun h => ite_eq_right h

end ClassQuotient

theorem via_abelian (g : Gal(K/F)) :
    ∃ (E : IntermediateField F K) (a : Gal(K/E)),
      IsAbelianGalois E K ∧ a.restrictScalars F = g := by
  let E := IntermediateField.fixedField (Subgroup.zpowers g)
  have he : E.fixingSubgroup = Subgroup.zpowers g :=
    IntermediateField.fixingSubgroup_fixedField _
  have hg : g ∈ E.fixingSubgroup := he.symm ▸ Subgroup.mem_zpowers g
  have : IsCyclic E.fixingSubgroup := by rw [he]; exact Subgroup.isCyclic_zpowers g
  have := isCyclic_of_surjective E.fixingSubgroupEquiv E.fixingSubgroupEquiv.surjective
  have := IsGalois.tower_top_of_isGalois F E K
  exact ⟨E, E.fixingSubgroupEquiv ⟨g,hg⟩, .of_isCyclic .., AlgEquiv.ext fun _ => rfl⟩

end OAI.NumberTheory.Langlands.PNT
