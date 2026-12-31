module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Locus
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# The locus test works with any nontrivial continuous cyclotomic cocycle
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Locus

open Module Module.End WeilDegree LocalWD.Away

variable {k G : Type} [Field k] [Group G]
    [TopologicalSpace k] [TopologicalSpace G]

/-- A continuous cocycle for χ, nonzero on at least one element in its kernel.
We will allow *any* such parameter where one usually takes an extension of
a tame character of inertia. -/
public structure Parameter (χ : G →* k) (c : G → k) : Prop where
  continuous : Continuous c
  mul (g h : G) : c (g*h) = c g + χ g * c h
  nonzero : ∃ g, χ g = 1 ∧ c g ≠ 0

variable {χ : G →* k} {c : G → k} (hc : Parameter χ c)

private def aux (a b : k) : End k (k × k) where
  toFun x := (a * x.1 + b * x.2, x.2)
  map_add' x y := Prod.ext (by simp; ring) rfl
  map_smul' t x := Prod.ext (by simp; ring) rfl

private def rep (hc : Parameter χ c) : FRep k G :=
  .of (W := k × k) {
    toFun g := aux (χ g) (c g)
    map_one' := by
      have := hc.mul 1 1
      simp at this
      apply LinearMap.ext
      intro x
      simp [aux, this]
    map_mul' g h := by
      rw [hc.mul, map_mul]
      apply LinearMap.ext
      intro x
      exact Prod.ext (by simp [aux]; ring) rfl }

section
omit [TopologicalSpace k]

private lemma quad (a b : k) :
    (aux a b - algebraMap k _ a) * (aux a b - 1) = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [aux, Algebra.algebraMap_eq_smul_one]

open Polynomial in
private lemma aux_ss {a b : k} (ha : a ≠ 1) :
    IsSemisimple (aux a b) := by
  have hp : Squarefree ((X - C a) * (X - C 1)) := by
    have h := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ha).isUnit
    exact squarefree_mul_iff.mpr
      ⟨h.isRelPrime, (prime_X_sub_C _).squarefree, (prime_X_sub_C _).squarefree⟩
  apply isSemisimple_of_squarefree_aeval_eq_zero hp
  simp [quad]

variable [CharZero k]

private lemma aux_iff (b : k) :
    IsSemisimple (aux 1 b) ↔ b = 0 := by
  have he : Jordan.ss (aux 1 b) = 1 := Jordan.ss_eq_one.mpr
    ⟨2, by simpa only [sq, map_one] using quad (1 : k) b⟩
  rw [← Jordan.ss_eq_self, he, eq_comm]
  constructor
  · intro h
    simpa [aux] using DFunLike.congr_fun h (0,1)
  · rintro rfl
    ext <;> simp [aux]

end

variable [CharZero k] [IsTopologicalRing k] [T2Space k]
    {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

include hc in
/-- Criterion with any parameter; for all continuous representations assume
monodromy w.r.t. one fixed Kummer cocycle. For independence apply the locus
theorem itself to an auxiliary extension. -/
public theorem criterion {i : W →* G} (hi : DenseRange i)
    (hχ : Continuous χ) (hnorm : ∀ w, χ (i w) = normChar W k w)
    {s : G → k} (hs : Continuous s) (D : FRep k G → WD k W)
    (hD : ∀ Y, Y.IsContinuous → Realizes (fun w => s (i w)) (Y.comp i) (D Y))
    {X : FRep k G} (hX : X.IsContinuous) (hss : IsSemisimple (X.ρ (i (frob W))))
    (g : G) :
    IsSemisimple (X.ρ g) ↔ χ g ≠ 1 ∨ c g • (D X).N = 0 := by
  rw [locus hi hX hss hχ hnorm hs (hD X hX)]
  by_cases hg : χ g ≠ 1
  · simp [hg]
  simp only [hg, false_or, smul_eq_zero]
  let Y := rep hc
  have hY : Y.IsContinuous := by
    intro x f
    change k × k at x
    change (k × k) →ₗ[k] k at f
    apply (IsModuleTopology.continuous_of_linearMap f).comp
      (f := fun g => (χ g * x.1 + c g * x.2, x.2))
    have := hc.continuous
    fun_prop
  have hYss : IsSemisimple (Y.ρ (i (frob W))) := by
    change IsSemisimple (aux (χ _) (c _))
    apply aux_ss
    rw [hnorm, normChar_apply, deg_frob, zpow_one]
    exact_mod_cast (show 1 < q W from one_lt_q).ne'
  have test (j : G) (hj : χ j = 1) : c j = 0 ↔ s j = 0 ∨ (D Y).N = 0 := by
    have h := locus hi hY hYss hχ hnorm hs (hD Y hY) j
    change IsSemisimple (aux (χ j) (c j)) ↔ _ at h
    simpa [hj, aux_iff, smul_eq_zero] using h
  obtain ⟨j, hj, hj'⟩ := hc.nonzero
  have hn : (D Y).N ≠ 0 := fun hz => hj' ((test j hj).mpr (.inr hz))
  rw [test g (not_ne_iff.mp hg), or_iff_left hn]

end OAI.NumberTheory.Langlands.WeightMonodromy.Locus
