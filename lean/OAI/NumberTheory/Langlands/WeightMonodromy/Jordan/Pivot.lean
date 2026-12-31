module

public import OAI.LinearAlgebra.Langlands.Saturate
public import OAI.ArithmeticGeometry.Langlands.Word.RedLin
public import OAI.ArithmeticGeometry.Langlands.WordFrame

/-!
# Pivot frames and their dual tests

To factor row reads through a smaller saturated system of coordinates
on words, use a split isometry spanning the space of rows to be read,
and its adjoint.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands

open Module Submodule Word

/-- Split isometry for reading a row subspace. -/
structure Pivot (K A B : Type) [NormedField K] [Fintype A] [Fintype B] where
  put : (A → K) →ₗ[K] (B → K)
  take : (B → K) →ₗ[K] (A → K)
  split : Function.LeftInverse take put
  norm_put (x) : ‖put x‖ ≤ ‖x‖
  norm_take (y) : ‖take y‖ ≤ ‖y‖

variable {K A B C : Type} [Fintype A] [Fintype B] [Fintype C]

namespace Pivot

open LinearAlgebra.Langlands

section

variable [NormedField K]

def comp (Q : Pivot K B C) (P : Pivot K A B) : Pivot K A C where
  put := Q.put.comp P.put
  take := P.take.comp Q.take
  split := Q.split.comp P.split
  norm_put _ := (Q.norm_put _).trans (P.norm_put _)
  norm_take _ := (P.norm_take _).trans (Q.norm_take _)

theorem norm_eq (P : Pivot K A B) (x) : ‖P.put x‖ = ‖x‖ :=
  (P.norm_put x).antisymm (by simpa only [P.split x] using P.norm_take (P.put x))

theorem of_isometry (T : End K (B → K)) (hT : ∀ x, ‖T x‖ = ‖x‖) :
    ∃ P : Pivot K B B, P.put = T := by
  have inj : Function.Injective T := (injective_iff_map_eq_zero _).mpr
    fun x hx ↦ norm_eq_zero.mp (by rw [← hT, hx, norm_zero])
  let e := LinearEquiv.ofInjectiveEndo T inj
  refine ⟨⟨T,e.symm.toLinearMap,e.symm_apply_apply,fun x ↦ (hT x).le,?_⟩, rfl⟩
  intro y
  rw [← hT]
  exact le_of_eq (congrArg _ (e.apply_symm_apply y))

theorem for_space [IsUltrametricDist K] (W : Submodule K (B → K)) :
    ∃ P : Pivot K (Fin (finrank K W)) B, LinearMap.range P.put = W := by
  obtain ⟨p,e,pe,he⟩ := exists_isometric_pivots W
  let put := W.subtype.comp e.symm.toLinearMap
  let take : (B → K) →ₗ[K] (Fin (finrank K W) → K) :=
    LinearMap.pi fun j ↦ LinearMap.proj (p j)
  have h (x : W) : take x.val = e x := (funext (pe x)).symm
  refine ⟨⟨put,take,fun x ↦ (h _).trans (e.apply_symm_apply _),?_,?_⟩, ?_⟩
  · intro x
    change ‖(e.symm x).val‖ ≤ _
    rw [← he, e.apply_symm_apply]
  · intro y
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ norm_le_pi_norm y (p j)
  · change LinearMap.range (W.subtype.comp _) = _
    simp

variable (P : Pivot K A B)

theorem hit {y} (hy : y ∈ LinearMap.range P.put) : P.put (P.take y) = y := by
  obtain ⟨x,rfl⟩ := hy
  rw [P.split x]

theorem span_take {I : Type} {f : I → B → K}
    (h : span K (Set.range f) = LinearMap.range P.put) :
    span K (Set.range (P.take ∘ f)) = ⊤ := by
  rw [Set.range_comp, ← map_span, h, ← LinearMap.range_comp,
    show P.take.comp P.put = LinearMap.id from LinearMap.ext P.split, LinearMap.range_id]

end

variable [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Coordinates read from a word. -/
def coords (P : Pivot K A B) (t : ℕ) :
    (B → Word K t) →ₗ[Word K t] (A → Word K t) :=
  dotAdj (redLin t P.put)

theorem onto (P : Pivot K A B) (t) : Function.Surjective (P.coords t) := by
  intro x
  refine ⟨dotAdj (redLin t P.take) x, ext_dot fun y ↦ ?_⟩
  rw [coords, dot_dotAdj, dot_dotAdj, redLin_leftInverse P.norm_take P.norm_put P.split y]

theorem eval (P : Pivot K A B) {x} (hx : ‖x‖ ≤ 1) {t} (w : B → Word K t) :
    redVec _ (P.put x) ⬝ᵥ w = redVec _ x ⬝ᵥ P.coords t w := by
  rw [coords, dot_dotAdj, ((redVec_self hx).map P.norm_put).eq]

theorem eval_take (P : Pivot K A B) {y} (hy : ‖y‖ ≤ 1) (mem : y ∈ LinearMap.range P.put)
    {t} (w : B → Word K t) :
    redVec _ y ⬝ᵥ w = redVec _ (P.take y) ⬝ᵥ P.coords t w := by
  rw [← P.eval ((P.norm_take _).trans hy), P.hit mem]

end Pivot

variable [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Choose a prescription from a spanning family. -/
theorem prescribe {I : Type} {f : I → A → K} (hs : span K (Set.range f) = ⊤)
    (hn : ∀ i, ‖f i‖ ≤ 1) : ∃ a : A → I, ∃ k, ApproxBasis (f ∘ a) k := by
  obtain ⟨b,hb,sp,li⟩ := exists_linearIndependent K (Set.range f)
  let B := Basis.mk li (by rw [Subtype.range_val, sp, hs])
  let e := (Pi.basisFun K A).indexEquiv B
  choose a ha using fun j ↦ hb (e j).property
  refine ⟨a, ApproxBasis.of_linearIndependent (fun i ↦ hn _) ?_⟩
  rw [show f ∘ a = Subtype.val ∘ e from funext ha]
  exact li.comp e e.injective

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
