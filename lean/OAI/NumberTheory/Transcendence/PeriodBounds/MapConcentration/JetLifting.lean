module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.StableGerms
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.RingTheory.TruncatedJet
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import Mathlib.RingTheory.Etale.Field
import OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly

/-!
# Tinting

Realizing constants through zoomed integer polynomials to high precision,
up to a common scalar factor. The zoom sees a jet algebra at a point
defined over an extension; constants in the extension can be exactly
lifted through the jets by polynomials over the base, before rounding.
Compare OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.Local (see MapConcentration notes and Rounding); jets from
OAI.RingTheory.Jet.Basic; ℓ¹ estimate adapted from Shared.MvPolynomial.Norm.

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

open OAI.RingTheory Budget

@[expose] public def ScaledIntegerApprox (B : Budget) (k : Type) [NormedField k] : Prop :=
  ∃ θ : k, ∀ x : k, B.OK 121 x → ∃ z : ℤ, B.OK 700 z ∧ B.OK (-200) (θ * z - x)

variable {ι E k : Type}
  [NontriviallyNormedField k] [NormedField E]
  [CharZero k] [NormedAlgebra k E] [FiniteDimensional k E]

/-- Lift extension constants through translation on jets. -/
private theorem liftConstants (m : ℕ) {a : ι → E}
    (ha : Function.Surjective (aeval (R := k) a)) :
    ∃ L : E →ₗ[k] MvPolynomial ι k,
      ∀ c, OAI.RingTheory.Jet.mk m (shift a 1 (map (algebraMap k E) (L c)) - C c) = 0 := by
  let F : MvPolynomial ι k →ₐ[k] Jet ι m E :=
    (((OAI.RingTheory.Jet.mk m).comp (shift a 1)).restrictScalars k).comp (mapAlgHom (Algebra.ofId k E))
  let π : Jet ι m E →ₐ[k] E := OAI.RingTheory.Jet.constant.restrictScalars k
  let i := F.range.val
  let g := π.comp i
  have surj : Function.Surjective g := by
    have e : π.comp F = aeval a := by
      ext j
      simp [F, π, shift_X]
    intro x
    obtain ⟨p, rfl⟩ := ha x
    exact ⟨F.rangeRestrict p, DFunLike.congr_fun e p⟩
  have nil : RingHom.ker π ^ (m + 1) = ⊥ := OAI.RingTheory.Jet.ker_constant_pow
  have nil' : IsNilpotent (RingHom.ker g) := by
    have h : (RingHom.ker g).map i ≤ RingHom.ker π :=
      Ideal.map_le_iff_le_comap.mpr le_rfl
    refine ⟨m + 1, bot_unique ?_⟩
    rw [← Ideal.comap_bot_of_injective i Subtype.val_injective, ← nil,
      ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono h _
  have := Algebra.FormallyEtale.of_isSeparable k E
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k E) g surj nil'
  have e : i.comp s = IsScalarTower.toAlgHom k E _ := by
    refine Algebra.FormallyUnramified.ext' π.toRingHom ⟨_, nil⟩ _ _ fun x => ?_
    exact (Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k E) g surj nil' x).trans
      (by simp [π])
  obtain ⟨L, hL⟩ := Module.projective_lifting_property
    F.rangeRestrict.toLinearMap s.toLinearMap F.rangeRestrict_surjective
  refine ⟨L, fun c => ?_⟩
  rw [map_sub, sub_eq_zero, OAI.RingTheory.Jet.mk_C]
  exact (congrArg i (LinearMap.congr_fun hL c)).trans (DFunLike.congr_fun e c)

omit [CharZero k] in
private theorem low (L : E →ₗ[k] MvPolynomial ι k) :
    ∃ n, ∀ c, (L c).totalDegree ≤ n := by
  let b := Module.finBasis k E
  refine ⟨Finset.univ.sup (fun i => (L (b i)).totalDegree), fun c => ?_⟩
  rw [← b.sum_repr c, map_sum]
  refine totalDegree_finsetSum_le fun i hi => ?_
  rw [map_smul]
  exact (totalDegree_smul_le ..).trans (Finset.le_sup (f := fun i => (L (b i)).totalDegree) hi)

open scoped NNReal

private theorem tail {m : ℕ} {p : MvPolynomial ι E} (hp : OAI.RingTheory.Jet.mk m p = 0)
    {r : E} (hr : ‖r‖ ≤ 1) : ‖shift 0 r p‖ ≤ ‖p‖ * ‖r‖ ^ m := by
  let b : ℝ≥0 := ⟨‖r‖, norm_nonneg _⟩
  apply (eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm E)
    (w := SeminormedRing.toRingSeminorm (MvPolynomial ι E)) (r := fun _ => b)
    (fun a => (norm_C a).le)
    (norm_cell (by intro; rw [Pi.zero_apply, norm_zero, zero_add]; exact le_rfl)) p).trans
  rw [l1_apply, norm_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  have hm : m < d.degree :=
    lt_of_not_ge fun h => mem_support_iff.mp hd (OAI.RingTheory.Jet.mk_eq_zero.mp hp d h)
  rw [radiusWeight_const]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hr hm.le)
    (norm_nonneg (p.coeff d))

open PolyAction

private theorem c_bound [Finite ι] {n : ℕ} {B : Budget} {F : Type} [SeminormedCommRing F]
    (small : (Fintype.card (Mon ι n) : ℝ) ≤ B 1)
    {p : MvPolynomial ι F} (hp : p.totalDegree ≤ n)
    (s : ℤ) (hc : ∀ d : Mon ι n, B.OK s (p.coeff d.val)) :
    B.OK (1 + s) p := by
  rw [OK, norm_eq_sum_on Mon.val Mon.val_injective (totalDegree_le_iff_Mon.mp hp), B.add]
  refine (Finset.sum_le_sum (fun d _ => (hc d).le)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right small (B.pos _).le

/-- Constants available in tint once degree and budget are large enough
and zoom small enough. -/
public theorem tint [Finite ι] [CompleteSpace k]
    {a : ι → E} (ha : Function.Surjective (aeval (R := k) a)) (m : ℕ) :
    ∃ (n : ℕ) (cost : ℝ),
    ∀ {B : Budget} {r : E} {d : ℕ} {R : ℝ},
      n ≤ d → cost ≤ B 1 → ‖r‖ ≤ 1 → ‖r‖ ^ m ≤ B (-300) →
      1 ≤ R → (∀ i, ‖a i‖ + 1 ≤ R) → R ^ d ≤ B 1 →
      ScaledIntegerApprox B k → Tint B a r d := by
  obtain ⟨L, hL⟩ := liftConstants m ha
  obtain ⟨n, hn⟩ := low L
  let T := LinearMap.toContinuousLinearMap L
  refine ⟨n, max ‖T‖ (Fintype.card (Mon ι n)), ?_⟩
  intro B r d R nd cost hr tiny s ha' hR grid
  obtain ⟨lc, small⟩ := max_le_iff.mp cost
  obtain ⟨θ, round⟩ := grid
  refine ⟨algebraMap k E θ, fun c hc => ?_⟩
  have bound : B.OK 121 (L c) := (T.le_opNorm c).trans
    ((mul_le_mul lc hc.le (norm_nonneg _) (B.pos _).le).trans_eq (B.add ..).symm)
  choose z cheap error using fun i : Mon ι n =>
    round ((L c).coeff i.val) (bound.of (norm_coeff_le ..))
  let f := fromCoeffs z
  have fd : f.totalDegree ≤ n := totalDegree_fromCoeffs _
  have fz (i : Mon ι n) : f.coeff i.val = z i := congrFun (coeffVec_fromCoeffs z) i
  refine ⟨f, fd.trans nd, (c_bound small fd 700 (fun i => (fz i) ▸ cheap i)).mono (by decide), ?_⟩
  let p := map (algebraMap k E) (L c)
  have pd : p.totalDegree ≤ n :=
    (OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly.totalDegree_map_le ..).trans (hn c)
  have pp : B.OK 121 p := bound.of (MvPolynomial.norm_map (norm_algebraMap' E) _).le
  let q := C (algebraMap k E θ) * map (algebraMap ℤ E) f - p
  have qd : q.totalDegree ≤ n :=
    (totalDegree_sub ..).trans (max_le ((deg_C_mul ..).trans
      ((OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly.totalDegree_map_le ..).trans fd)) pd)
  have qq : B.OK (1 + -200) q := c_bound small qd (-200) (fun i => by
    simpa [q, p, coeff_C_mul, coeff_map, fz] using
      (error i).of (norm_algebraMap' E (θ * z i - (L c).coeff i.val)).le)
  have inc {g : MvPolynomial ι E} {t : E} {j : ℤ} (gd : g.totalDegree ≤ n)
      (ht : ‖t‖ ≤ 1) (gg : B.OK j g) : B.OK (j + 1) (shift a t g) := by
    refine (norm_shift_pow s (fun i => (add_le_add le_rfl ht).trans (ha' i))
      (gd.trans nd)).trans ?_
    rw [B.add]
    exact mul_le_mul gg.le hR (by positivity) (B.pos _).le
  have e : B.OK (-140) (shift a r p - C c) := by
    have comp : shift a r = (shift (0 : ι → E) r).comp (shift a 1) := by
      ext; simp [shift_X]
    rw [comp, AlgHom.comp_apply, ← shift_C 0 r c, ← map_sub]
    exact (tail (hL c) hr).trans ((mul_le_mul
      ((inc pd norm_one.le pp).sub hc.C).le tiny (by positivity) (B.pos _).le).trans
        (by rw [← B.add]; exact B.mono (by decide)))
  have h := (inc qd hr qq).add e
  rw [show q = _ - p from rfl, map_sub, map_mul, shift_C, sub_add_sub_cancel] at h
  exact h.mono (by decide)

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
