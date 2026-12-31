module

public import OAI.NumberTheory.Langlands.Tensor.Flats
public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Bridge
import OAI.NumberTheory.Langlands.Tensor.Limit
import OAI.NumberTheory.Langlands.Tensor.Preorder
import OAI.NumberTheory.Langlands.Tensor.GaugeBasic
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Flats and field extension

Any finite subset of a Hilbert space embeds in a finite-dimensional
one preserving distances. Thus to have flats it is enough to have
finite-dimensional ones, by closedness of realizations.

We also show flats persist if comparisons reflect along a field extension.
For finite sites the ordinary supply bridge transfers the entire price.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Comparisons

open Price

variable {K L : Type} [Field K] [Field L] {R : Comparisons K} {S : Comparisons L}

theorem general (h : R.Flats) (X : Type) [SeminormedAddCommGroup X] [InnerProductSpace ℝ X] :
    ∃ p : Price X K, p.MetricLaw .trivial ∧ p.Respects R := by
  rw [← realizes_dist_iff]
  apply realizes_of_finite
  intro s _
  let f (x : s) := SeparationQuotient.mk (x : X)
  let E := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let g (x) : E := ⟨f x, Submodule.subset_span (Set.mem_range_self _)⟩
  let e := (stdOrthonormalBasis ℝ E).repr
  have q := ((realizes_dist_iff ..).mpr (h _)).pull (fun x => e (g x))
  simp only [e.isometry.dist_eq] at q
  exact q

variable [GaugeAPI] [UpgradeAPI]


section Finite

variable {X : Type} [Finite X] [Nonempty X]

open Test in
noncomputable def extendField (f : K →+* L) : Test X K →+* Test X L where
  toFun := lift (fun A t => mk A (f ∘ t)) (by
    intro _ _ _ _ _ _ _ _ g h
    exact Test.pad g ⟨h.fmt, fun _ => congrArg f (h.coeff _),
      fun b hb => by rw [Function.comp_apply, h.zero b hb, map_zero]⟩)
  map_zero' := by
    change lift _ _ (mk (α := Empty) .triv 0) = _
    simp [lift_mk, Function.comp_def]
    rfl
  map_one' := by simp [one_def, lift_mk, Function.comp_def]
  map_mul' x y := by
    induction x using ind
    induction y using ind
    simp [mk_mul, lift_mk, Function.comp_def, outer]
    rfl
  map_add' x y := by
    induction x using ind
    induction y using ind
    rw [mk_add, lift_mk, lift_mk, lift_mk, mk_add]
    apply congrArg _
    funext i
    cases i <;> rfl

theorem liftPrice (hS : S.Rules) (f : Test X K →+* Test X L)
    (reflect : ∀ x y, S (f x) (f y) → R x y)
    {p : Price X K} (hp : p.Law .trivial) (r : p.Respects R) :
    ∃ q : Price X L, q.Law .trivial ∧ q.Respects S ∧ ∀ x, q (f x) = p x := by
  have b : Bridge p S .trivial f.toMonoidHom (fun x y => f x = y) := by
    refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · rintro x _ y _ rfl rfl
      exact map_add ..
    · rintro x _ y _ rfl rfl
      exact map_mul ..
    · rintro x _ u rfl c
      exact r.le (reflect _ _ c)
    · intro a
      by_cases ha : a = 0
      · refine ⟨0, 0, map_zero _, ?_, by rw [hp.zero_eq_bot hp.one]; exact bot_le⟩
        subst a
        rw [show (fun _ : Unit => (0 : L)) = 0 from rfl, Test.mk_zero]
        exact hS.legal.refl _
      refine ⟨1, 1, map_one _, hS.of_restricts ?_, by rw [hp.one, Tariff.charge_trivial ha]⟩
      simpa using (Test.Restricts.of_card (.triv (X := X)) (fun _ : Unit => a))
  obtain ⟨q, hq, s, eq, _⟩ := b.extend hp.toWeakLaw hS.legal
  exact ⟨q, hq, s, eq⟩

end Finite

public theorem flatsProof : FlatsAPI where
  general := general
  ascend {K L} _ _ {R S} h hS _ f reflect k := by
    rw [← realizes_dist_iff]
    apply realizes_of_finite
    intro s _
    obtain ⟨p, hp, r, gap⟩ := ((realizes_dist_iff ..).mpr (h k)).pull (fun x : s => x.val)
    let F : Test s K →+* Test s L := extendField f
    have Fmk {α} [Finite α] (A : Format s α) (t : α → K) :
        F (.mk A t) = .mk A (f ∘ t) := Test.lift_mk ..
    have back (x y) : S (F x) (F y) → R x y := by
      induction x using Test.ind
      induction y using Test.ind
      rw [Fmk, Fmk]
      exact reflect
    obtain ⟨q, hq, z, eq⟩ := liftPrice hS F back hp r
    refine ⟨q, hq, z, ?_⟩
    intro x y
    rw [← gap]
    simp [Price.gap, width, eval, ← eq, Fmk, Function.comp_def]

end OAI.NumberTheory.Langlands.Tensor.Comparisons
