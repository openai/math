module

public import OAI.NumberTheory.Langlands.AddCharacter
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Removing triangular constraints by duality

An elementary character duality argument for additive lattices. This will
turn information about matrix frequencies, obtained subject to triangular
constraints, into a full matrix probe.
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open NumberTheory.Langlands

section
variable {A : Type} [AddCommGroup A]

private theorem independence :
    LinearIndependent ℂ (fun c : AddChar A ℂ => (c : A → ℂ)) :=
  (linearIndependent_monoidHom (Multiplicative A) ℂ).comp AddChar.toMonoidHomEquiv
    AddChar.toMonoidHomEquiv.injective

/-- Elementary compact duality, by a finite separating polynomial
(as in `OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra`) and independence of characters. -/
private theorem separate [TopologicalSpace A] [CompactSpace A]
    (D : Subgroup (AddChar A ℂ)) (hD : ∀ d ∈ D, IsLocallyConstant ⇑d)
    (a b : AddChar A ℂ) (hc : IsClosed {x | a x ≠ b x})
    (h : ∀ x, (∀ d ∈ D, d x = 1) → a x = b x) :
    ∃ d ∈ D, a = b * d := by
  classical
  let S := {x | a x ≠ b x}
  have det (x : S) : ∃ d ∈ D, d x.val ≠ 1 := by
    by_contra! hn
    exact x.prop (h x hn)
  choose f hf hn using det
  let c (x : S) := f x x.val
  obtain ⟨s,hs⟩ := hc.isCompact.elim_finite_subcover (ι := S)
    (fun x => f x ⁻¹' {c x}) (fun x => hD _ (hf x) _)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,rfl⟩)
  let P (t : Finset S) (q : AddChar A ℂ) (x) := q x * ∏ y ∈ t, (f y x - c y)
  let C (q : AddChar A ℂ) := (q * ·) '' (D : Set _)
  let V (q) := Submodule.span ℂ ((fun c : AddChar A ℂ => (c : A → ℂ)) '' C q)
  have hp (q) (t : Finset S) : ∀ r ∈ C q, P t r ∈ V q := by
    induction t using Finset.induction_on with
    | empty =>
      intro r hr
      exact Submodule.subset_span ⟨r,hr,funext fun x => by simp [P]⟩
    | @insert y t hy ih =>
      intro r hr
      have he : P (insert y t) r = P t (r * f y) - c y • P t r := by
        funext x
        simp [P,Finset.prod_insert hy]
        ring
      rw [he]
      refine (V q).sub_mem (ih _ ?_) (Submodule.smul_mem _ _ (ih _ hr))
      obtain ⟨d,hd,rfl⟩ := hr
      exact ⟨_, D.mul_mem hd (hf y), (mul_assoc ..).symm⟩
  have eq : P s a = P s b := by
    funext x
    unfold P
    by_cases he : a x = b x
    · rw [he]
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs he)
    rw [Finset.prod_eq_zero hy (sub_eq_zero.mpr hxy), mul_zero, mul_zero]
  have hh : ¬ Disjoint (C a) (C b) := by
    intro hd
    have va := hp a s a ⟨1,D.one_mem,mul_one a⟩
    rw [eq] at va
    have vb := hp b s b ⟨1,D.one_mem,mul_one b⟩
    have hz := Submodule.disjoint_def.mp (independence.disjoint_span_image hd) _ va vb
    have h0 : P s b 0 ≠ 0 := by
      simp only [P, AddChar.map_zero_eq_one, one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun y _ => sub_ne_zero.mpr (hn y).symm
    exact h0 (congrFun hz 0)
  obtain ⟨_,⟨d,hd,rfl⟩,e,he,hde⟩ := Set.not_disjoint_iff.mp hh
  change b * e = a * d at hde
  exact ⟨_, D.mul_mem he (D.inv_mem hd), by rw [← mul_assoc, hde, mul_inv_cancel_right]⟩

end

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) K

private def corrections (n : ℕ) (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] : AddSubgroup (Matrix (Fin n) (Fin n) K) where
  carrier := {X | X.BlockTriangular id ∧ ∀ i, ‖X i i‖ < 1}
  zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h.2 i) (h'.2 i))⟩
  neg_mem' h := ⟨h.1.neg, fun i => by simpa using h.2 i⟩

omit [LocalFld K] in
private lemma correction_unit {X : Mat} (h : X ∈ corrections n K) :
    ‖(1+X).det‖ = 1 := by
  have h1 : (1 : Mat).BlockTriangular id := Matrix.blockTriangular_one
  rw [Matrix.det_of_isUpperTriangular (h1.add h.1), norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Matrix.add_apply, Matrix.one_apply_eq]
  refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (by simp) (h.2 i).le)) ?_
  by_contra! he
  have := (IsUltrametricDist.norm_add_le_max (1 + X i i) (-X i i)).trans_lt
    (max_lt he (by simpa using h.2 i))
  simp at this

omit [LocalFld K] in
private lemma correction_dual {ψ : AddCharacter K} (hψ : ψ ≠ 1) (Z : Mat)
    (h : ∀ X ∈ corrections n K, ψ ((Z * X).trace) = 1) :
    (∀ i j, j < i → Z i j = 0) ∧
      ∀ i z, ‖z‖ < 1 → ψ (z * Z i i) = 1 := by
  have test {i j} (hij : j ≤ i) (z : K) (hz : i = j → ‖z‖ < 1) :
      ψ (z * Z i j) = 1 := by
    rw [← smul_eq_mul, ← Matrix.trace_single_mul, Matrix.trace_mul_comm]
    apply h
    refine ⟨?_, ?_⟩
    · intro i' j' hij'
      rw [Matrix.single, Matrix.of_apply, ite_eq_right]
      rintro ⟨rfl,rfl⟩
      exact (not_lt_of_ge hij) hij'
    · intro k
      rw [Matrix.single, Matrix.of_apply]
      split
      · next he => exact hz (he.2.trans he.1.symm)
      · simp
  refine ⟨?_, fun _ z hz => test le_rfl z (fun _ => hz)⟩
  intro i j hij
  by_contra he
  exact hψ (AddCharacter.ext fun t => by
    simpa only [AddCharacter.one_apply, div_mul_cancel₀ _ he] using
      test hij.le (t / Z i j) (by rintro rfl; exact (lt_irrefl _ hij).elim))

/-- Lift a frequency from a triangular stationarity condition. -/
public theorem triangular_duality {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {L : Type} [AddCommGroup L] [TopologicalSpace L] [CompactSpace L]
    (t : L →ₜ+ Mat) (χ : AddChar L ℂ) (hc : IsLocallyConstant χ)
    (Y : Mat)
    (h : ∀ x : L, (∀ i j, j < i → (t x * Y) i j = 0) →
      (∀ i z, ‖z‖ < 1 → ψ (z * (t x * Y) i i) = 1) →
      χ x = ψ ((t x * Y).trace)) :
    ∃ Z : Mat, ‖Z.det‖ = ‖Y.det‖ ∧ ∀ x : L, χ x = ψ ((t x * Z).trace) := by
  let e (X : Mat) : AddChar L ℂ := {
    toFun x := ψ ((t x * Y * X).trace)
    map_zero_eq_one' := by simp
    map_add_eq_mul' x y := by simp [add_mul]
  }
  let d : Multiplicative (corrections n K) →* AddChar L ℂ := {
    toFun X := e X.toAdd.val
    map_one' := by ext; simp [e]
    map_mul' X X' := by ext; simp [e, mul_add]
  }
  have he (X) : IsLocallyConstant ⇑(e X) :=
    (ψ.locallyConstant_ultra.comp (fun z => (z : ℂ))).comp_continuous (by fun_prop)
  have hD : ∀ a ∈ d.range, IsLocallyConstant ⇑a := by
    rintro _ ⟨X,rfl⟩; exact he _
  have hc' : IsClosed {x | χ x ≠ e 1 x} :=
    isOpen_compl_iff.mp (by
      simp only [Set.compl_ofPred, not_not, ne_eq]
      exact hc.prodMk (he 1) {p | p.1 = p.2})
  have hh (x) (hx : ∀ a ∈ d.range, a x = 1) : χ x = e 1 x := by
    have ⟨h₁,h₂⟩ := correction_dual hψ (t x * Y) (fun X hX =>
      Subtype.ext (hx (e X) ⟨Multiplicative.ofAdd ⟨X,hX⟩,rfl⟩))
    simpa [e] using h x h₁ h₂
  obtain ⟨_,⟨X',rfl⟩,eq⟩ := separate _ hD _ _ hc' hh
  let X := X'.toAdd
  refine ⟨Y * (1 + X.val), ?_, ?_⟩
  · rw [Matrix.det_mul, norm_mul, correction_unit X.prop, mul_one]
  · intro x
    rw [eq]
    change e 1 x * e X.val x = _
    simp [e, mul_add, ← mul_assoc]

end OAI.RepresentationTheory.Langlands.SCusp.Hess
