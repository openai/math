module

public import OAI.NumberTheory.ShaAV.AG.CI.Theory
public import OAI.NumberTheory.ShaAV.AG.CI.Arc
import OAI.NumberTheory.ShaAV.AG.CI.Triangular
import OAI.NumberTheory.ShaAV.Inf.Fraction
import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.Taylor.Weight

/-!
# Lower Hilbert bound from a transverse intersection

At each point of the intersection we can use linear combinations of the
equations as local parameters. Their monomials times separators contribute
to a lower bound for the Hilbert function, via triangularity in formal arcs
based at all points of the intersection.
-/

namespace SAV.CI

open MvPowerSeries

@[elab_as_elim] private lemma single_induction {σ : Type*}
    {motive : (σ →₀ ℕ) → Prop} (a : σ →₀ ℕ)
    (zero : motive 0)
    (step : ∀ i b, motive b → motive (b + Finsupp.single i 1)) :
    motive a := by
  refine Finsupp.induction₂ a zero (fun i n b _ hn ih => ?_)
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih => rw [Finsupp.single_add, ← add_assoc]; exact step _ _ ih

variable [SmoothKit] {X : AV} {M d : ℕ} {f : Fin X.g → X → ℂ}
  (hf : ∀ i, f i ∈ X.forms d) (ht : X.Transverse d f)
  (hM : ∀ n, Interp X.toPV d f (M+n*d))

variable (ξ : zeros f → X.Arc (Fin X.g))
  (hb : ∀ x, (ξ x).base = x)
  (hv : ∀ x, LinearIndependent ℂ (ξ x).velocity)

include hf ht hb hv

/-- A degree `d` form vanishing everywhere on the intersection,
with prescribed linear component at one of its points. -/
private lemma exists_linear (x : zeros f) (goal : Fin X.g → ℂ) :
    ∃ q ∈ X.forms d,
      (∀ y, constantCoeff ((ξ y).form d q) = 0) ∧
      ∀ j, coeff (Finsupp.single j 1) ((ξ x).form d q) = goal j := by
  let A := Matrix.of fun i (j : Fin X.g) =>
    coeff (Finsupp.single j 1) ((ξ x).form d (f i))
  have hinv : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Ne,
      ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hne, h⟩
    apply hne
    refine (X.transverseAt_iff_form hf (ξ x) (hb x) (hv x)).mp
      (ht _ x.property) v (fun i => ?_)
    simpa [A, Matrix.mulVec, dotProduct, mul_comm] using congrFun h i
  obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hinv goal
  have hm (i : Fin X.g) : c i • f i ∈ X.forms d := (X.forms d).smul_mem _ (hf i)
  refine ⟨∑ i, c i • f i, Submodule.sum_mem _ (fun i _ => hm i), ?_, ?_⟩
  · intro y
    rw [← Aug.res_series, (ξ y).res_form, hb, Finset.sum_apply]
    simp [mem_zeros.mp y.property]
  · intro j
    rw [(ξ x).form_sum _ (fun i _ => hm i), map_sum]
    simp_rw [(ξ x).form_smul _ (hf _), map_smul]
    exact congrFun hc j

include hM

open Classical in
private lemma exists_initial (x : zeros f) {a : Fin X.g →₀ ℕ} {n : ℕ} (hn : a.degree ≤ n) :
    ∃ w : X.forms (M+n*d), ∀ y, Initial ((ξ y).formLinear _ w) a (if y = x then 1 else 0) := by
  induction a using single_induction generalizing n with
  | zero =>
    obtain ⟨w, hw, he⟩ := (hM n).surj (fun y => if y = x then 1 else 0)
    refine ⟨⟨w, hw⟩, fun y => Initial.of_constant ?_⟩
    rw [(ξ y).formLinear_apply, ← Aug.res_series, (ξ y).res_form, hb]
    exact he y
  | step i b ih =>
    rw [map_add, Finsupp.degree_single] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨w, hw⟩ := ih (Nat.le_of_succ_le_succ hn)
    obtain ⟨q, hq, hz, hlin⟩ := exists_linear hf ht ξ hb hv x
      (fun j => if j = i then 1 else 0)
    rw [Nat.succ_mul, ← add_assoc]
    refine ⟨⟨_, X.mul_mem w.property hq⟩, fun y => ?_⟩
    rw [(ξ y).formLinear_apply, Subtype.coe_mk, (ξ y).form_mul w.property hq]
    refine (hw y).mul_linear (hz y) i (fun hne => ?_)
    have : y = x := by simpa using hne
    exact this ▸ hlin

public lemma lower (n : ℕ) :
    (zeros f).ncard * (n + X.g).choose X.g ≤ Module.finrank ℂ (X.forms (M+n*d)) := by
  classical
  let I := zeros f × {a : Fin X.g →₀ ℕ // a.degree ≤ n}
  choose w hw using fun i : I => exists_initial hf ht hM ξ hb hv i.1 i.2.property
  have li : LinearIndependent ℂ w := by
    refine triangular (fun i => i.2.val.degree)
      (fun i => (coeff i.2.val).comp ((ξ i.1).formLinear _)) w ?_ ?_
    · intro i
      rw [LinearMap.comp_apply, (hw i i.1).coeff_eq _ le_rfl]
      simp
    · intro i j hle hne
      rw [LinearMap.comp_apply, (hw j i.1).coeff_eq _ hle]
      split
      · rename_i h
        rw [if_neg (show i.1 ≠ j.1 from fun h' => hne (Prod.ext h' (Subtype.ext h)))]
      · rfl
  letI : Finite I := li.finite
  letI := Fintype.ofFinite I
  have hc := li.fintype_card_le_finrank
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_coe_set_eq,
    Taylor.card_degree_le, Nat.card_fin] at hc
  exact hc

end SAV.CI
