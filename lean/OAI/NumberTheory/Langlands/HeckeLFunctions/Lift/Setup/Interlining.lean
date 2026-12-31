module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Light
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Quill

/-!
# Pre-brackets

Paper 3 §25 cart:bracket, on representatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


section
variable {A B : CommAlgCat.{0} k}

/-- Thread with units. -/
def twine (f : A ⟶ B) : (ℕ → Aˣ) →* (ℕ → Bˣ) where
  toFun u i := unitsMap f (u i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

end

abbrev LineSeq (X : D.Test) (s : U.ord.S) := ℕ → (U.ord.O s X)ˣ

variable {U} {X Y : D.Test} {s t : U.ord.S} {p q : P}

/-- Write units downstairs. -/
abbrev body (u : U.LineSeq X s) : U.WireSeq X s := fun i => u i

lemma logU_mul (u v) :
    U.logU s X (u*v) = U.logU s X u + U.logU s X v := by
  funext i
  rw [Pi.add_apply, logU_apply, logU_apply, logU_apply, Pi.mul_apply, map_mul, Trop.prin_mul]

lemma logU_inv (u) : U.logU s X u⁻¹ = -U.logU s X u := by
  funext i
  rw [Pi.neg_apply, logU_apply, logU_apply, Pi.inv_apply, map_inv, Trop.prin_inv]

lemma logU_res (a : s ≤ t) (u) :
    U.logU t X (twine (U.ord.res a X) u) = U.logU s X u := by
  funext i
  rw [logU_apply, logU_apply]
  congr 1
  apply Units.ext
  exact congrArg (fun f => f (u i)) (U.res_toMer a X)


variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
    {V : Setup D' P'} [V.Good]
    {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {t' : V.ord.S} {X' : D'.Test}

lemma logU_transport (a : U.Compare V F φ)
    (g : U.ord.Transports V.ord F φ s t') (u) :
    V.logU t' X' (twine (g.map X') u) =
      (a.mapping X').dSeq (U.logU s _ u) := by
  funext i
  rw [Deco.Hom.dSeq_apply, logU_apply, logU_apply, Trop.map_prin]
  congr 1
  apply Units.ext
  exact congrArg (fun f => f (u i)) (U.transport_toMer V a g X')

lemma logU_pull (f : Y ⟶ X) (u) :
    U.logU s Y (twine (U.ord.pull s f) u) =
      (U.family.hom f).dSeq (U.logU s X u) :=
  pull_logU ..

lemma nib_body (u) :
    U.nib s X (body u) = 0 ⊔ U.logU s X u := by
  funext i
  rw [Pi.sup_apply, logU_apply]
  exact Trop.pair_unit k (unitsMap (U.toMer s X) (u i))

variable {b : Bool} {u v : U.LineSeq X s}

lemma paidNib_body (h : U.Clipped b X (U.logU s X u)) :
    U.PaidNib b s X (body u) := by
  refine h.mono ?_
  rw [abs_of_nonneg (nib_nonneg _ _ _ _), nib_body]
  exact sup_le (abs_nonneg _) (le_abs_self _)


lemma logU_clipped (h : U.PaidNib b s X (body u))
    (j : U.PaidNib b s X (body u⁻¹)) :
    U.Clipped b X (U.logU s X u) := by
  rw [PaidNib,nib_body] at h j
  rw [logU_inv] at j
  have e := h.add j.neg
  rw [sup_comm, sup_comm (a := (0 : (U.dec X).DSeq)), ← sub_eq_add_neg] at e
  rwa [show ∀ z : (U.dec X).DSeq, z ⊔ 0 - (-z ⊔ 0) = z from posPart_sub_negPart] at e

namespace Equation

lemma forward (h : U.Equation s X p u) : U.Ragged s X p (body u) where
  fit := h.fit
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := h.tests
    exact ⟨_,l,f,_,r,t,fun i => by simpa using (b i).pos⟩

lemma backward (h : U.Equation s X p u) : U.Ragged s X (-p) (body u⁻¹) where
  fit := h.fit.neg
  holds := by
    obtain ⟨_,l,f,_,r,t,b⟩ := h.tests
    exact ⟨_,l,f,_,r,t,fun i => by simpa [body] using (b i).neg⟩


variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma pack (h : U.Ragged s X p (body u)) (j : U.Ragged s X (-p) (body u⁻¹))
    (ok : (U.dec X).DOk (U.logU s X u)) : U.Equation s X p u where
  fit := h.fit
  tests := by
    obtain ⟨_,l,f,_,r,t,b⟩ := h.pair j
    refine ⟨_,l,f,_,r,t,fun i => ⟨h.fit, f.smul _, ?_, ?_⟩⟩
    · rw [one_smul]; exact (b i).1
    · rw [one_smul]; exact (b i).2
  ok := ok

lemma inv (h : U.Equation s X p u) : U.Equation s X (-p) u⁻¹ := by
  refine pack h.backward ?_ ?_
  · rw [neg_neg,inv_inv]; exact h.forward
  · rw [logU_inv]; exact h.ok.neg

lemma mul (h : U.Equation s X p u) (j : U.Equation s X q v) :
    U.Equation s X (p+q) (u*v) := by
  refine pack (h.forward.mul j.forward) ?_ ?_
  · rw [neg_add, mul_inv]
    exact h.backward.mul j.backward
  · rw [logU_mul]; exact h.ok.add j.ok

lemma neutral : U.Equation s X 0 1 := by
  refine pack (.tight fun i => .one) ?_ ?_
  · rw [neg_zero,inv_one]
    exact .tight fun i => .one
  · rw [logU_one]
    exact .zero


lemma res (h : U.Equation s X p u) (a : s ≤ t) :
    U.Equation t X p (twine (U.ord.res a X) u) := by
  refine pack (h.forward.res a) ?_ ?_
  · rw [← map_inv]; exact h.backward.res a
  · rw [logU_res]; exact h.ok

lemma pull (h : U.Equation s X p u) (f : Y ⟶ X) :
    U.Equation s Y p (twine (U.ord.pull s f) u) := by
  refine pack (h.forward.pull f) ?_ ?_
  · rw [← map_inv]; exact h.backward.pull f
  · rw [logU_pull]; exact h.ok.map _

omit [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] in
lemma transport [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P']
    {u} (h : U.Equation s (F.obj X') p u) (a : U.Compare V F φ)
    (g : U.ord.Transports V.ord F φ s t') :
    V.Equation t' X' (φ p) (twine (g.map X') u) := by
  refine pack (h.forward.transport a g) ?_ ?_
  · rw [← map_inv, ← map_neg]; exact h.backward.transport a g
  · rw [logU_transport a]; exact h.ok.map _

end Equation
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
