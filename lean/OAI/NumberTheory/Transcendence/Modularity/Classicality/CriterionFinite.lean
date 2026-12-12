module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionPartial
import OAI.NumberTheory.Transcendence.Modularity.Classicality.DetectionBase

/-!
# Finiteness of slash orbit in absence of E₂
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

open scoped Manifold
open Topology Polynomial

variable {f : Series} {k : ℕ} (P : Relation f k)

private def point (z : ℍ) : QFunc →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp (widthAlgebra 1).val.toRingHom

private theorem translates (h : ¬P.Has .anomaly) (F : QFunc) (hf : seriesHom 1 F = f)
    (γ : SL(2, ℤ)) (z : ℍ) :
    P.eval (E2 z) (E₄ z) (discriminant z) ((F.val ∣[(2:ℤ)] γ) z) = 0 := by
  have van : P.eval anE anA anD F = 0 := by
    apply seriesHom_injective 1
    rw [P.map_eval, series_anE, series_anA, series_anD, hf, map_zero]
    exact P.van
  have eq : P.eval (E2 (γ • z)) (E₄ (γ • z)) (discriminant (γ • z)) (F.val (γ • z)) = 0 :=
    ((P.map_eval (point (γ • z)) anE anA anD F).symm.trans
      ((congrArg _ van).trans (map_zero _)))
  let x := denom γ z
  have hx : x ≠ 0 := denom_ne_zero γ z
  have hγ : γ ∈ Γ(1) := by rw [Gamma_one_top]; trivial
  have a : E₄ (γ • z) = x^4 * E₄ z :=
    pure_cov (pure_full (k := 4) E₄) γ hγ z
  have d : discriminant (γ • z) = x^12 * discriminant z :=
    pure_cov (pure_full (k := 12) (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) γ hγ z
  have t : F.val (γ • z) = x^2 * (F.val ∣[(2:ℤ)] γ) z := by
    rw [SL_slash_apply, zpow_neg]
    norm_num
    field_simp
    rfl
  rw [P.no_anomaly h _ (x^2 * E2 z), a, d, t, P.scale] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hx)

private theorem sparse (z a d t : ℂ) (u : Fin (k+1) → ℂ)
    (inj : Function.Injective u)
    (van : ∀ i, P.eval z a d (u i) = 0) :
    P.par .target z a d t = 0 := by
  let p := P.eval (C z) (C a) (C d) X
  have degree : p.natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
    rw [Word.eval, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      ← map_intCast (C (R := ℂ)), ← mul_assoc, ← map_mul]
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C, zero_add, natDegree_X_pow]
    have := P.wt i
    unfold Word.wt at this
    omega
  have zero : p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p inj (fun i => ?_) ?_
    · change evalRingHom (u i) (P.eval _ _ _ _) = 0
      rw [P.map_eval]; simpa using van i
    rw [Fintype.card_fin]; omega
  have dc (x : ℂ) : derivative' (C x) = 0 := derivative_C
  have dx : derivative' (X : ℂ[X]) = 1 := derivative_X
  have e := P.differential derivative' (C z) (C a) (C d) X (dc a) (dc d)
  unfold p at zero
  rw [dc, dx, mul_zero, zero_add, mul_one, zero, map_zero] at e
  have ev := congrArg (evalRingHom t) e.symm
  rw [P.map_par] at ev
  simpa using ev

-- As in MixedTate.Elliptic.MCurve.Normal.holo_ext.
private theorem holo_sep {g h : ℍ → ℂ} (hg : MDiff g) (hh : MDiff h)
    (hne : g ≠ h) (z : ℍ) :
    ∀ᶠ y in 𝓝[≠] (z:ℂ), g (ofComplex y) ≠ h (ofComplex y) := by
  by_contra! freq
  have ag := (UpperHalfPlane.mdifferentiable_iff.mp hg).analyticOnNhd isOpen_upperHalfPlaneSet
  have ah := (UpperHalfPlane.mdifferentiable_iff.mp hh).analyticOnNhd isOpen_upperHalfPlaneSet
  refine hne (funext fun w => ?_)
  simpa using ag.eqOn_of_preconnected_of_frequently_eq ah
    (convex_halfSpace_im_gt 0).isPreconnected z.im_pos freq (x := (w:ℂ)) w.im_pos

theorem finite_orbit (hmin : P.Minimal) (h : ¬P.Has .anomaly)
    (F : QFunc) (hf : seriesHom 1 F = f) :
    (Set.range fun γ : SL(2,ℤ) => F.val ∣[(2:ℤ)] γ).Finite := by
  let D := P.par .target anE anA anD F
  have dne : D.val ≠ 0 := by
    intro e
    have eq := congrArg (seriesHom 1) (show P.par .target anE anA anD F = 0 from Subtype.ext e)
    rw [P.map_par, series_anE, series_anA, series_anD, hf, map_zero] at eq
    exact P.gradient_ne hmin P.has_target eq
  by_contra hh
  let e := Set.Infinite.natEmbedding _ hh
  let g (i : Fin (k+1)) := (e i.val).val
  have inj : Function.Injective g :=
    Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  have mem (i) : g i ∈ Set.range fun γ : SL(2,ℤ) => F.val ∣[(2:ℤ)] γ :=
    (e _).property
  have holo (i) : MDiff (g i) := by
    obtain ⟨γ,he⟩ := mem i
    rw [← he]
    exact (Width.regular F.property).holo.slash _ _
  let z : ℍ := default
  have a := holo_sep (Width.regular D.property).holo mdifferentiable_const dne z
  have b : ∀ᶠ y in 𝓝[≠] (z:ℂ), ∀ i j, i ≠ j → g i (ofComplex y) ≠ g j (ofComplex y) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij => holo_sep (holo i) (holo j) (inj.ne hij) _
  obtain ⟨y,dy,sep⟩ := (a.and b).exists
  let w := ofComplex y
  apply dy
  change point w D = 0
  unfold D
  rw [P.map_par]
  refine sparse P _ _ _ _ (fun i => g i w)
    (fun i j he => of_not_not (fun hij => sep i j hij he)) (fun i => ?_)
  obtain ⟨γ,e⟩ := mem i
  rw [← e]
  exact translates P h F hf γ w

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
