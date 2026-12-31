module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier.Enlarge

/-! Cutting to one word: inverse hulls stay full. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier

open FundamentalCurve CategoryTheory

variable {k L W : Type} [Field k] [Ring L] [Algebra k L] [Ring W] [Algebra k W]
  {R T : CommAlgCat.{0} k}
  {τ : T →ₐ[k] L}

theorem Full.cut (h : Full τ) (A : Subalgebra k L) (put : W →ₐ[k] L)
    (mem : ∀ x, put x ∈ A)
    (lift : ∀ {S : CommAlgCat.{0} k} (σ : S →ₐ[k] L), (∀ x, σ x ∈ A) →
      ∃ β, put.comp β = σ)
    (f : R ⟶ T) (hf : ∀ x, τ (f x) ∈ A)
    (u : Tˣ) (hu : τ u ∈ A) (hu' : τ ↑u⁻¹ ∈ A) :
    ∃ (S : CommAlgCat.{0} k) (i : R ⟶ S) (j : S ⟶ T) (v : Sˣ) (β : S →ₐ[k] W),
      i ≫ j = f ∧ j v = u ∧ Full β ∧ ∀ x, put (β x) = τ (j x) := by
  let B := A.comap τ
  let S := CommAlgCat.of k B
  let i : R ⟶ S := CommAlgCat.ofHom (f.hom.codRestrict B hf)
  let j : S ⟶ T := CommAlgCat.ofHom B.val
  let v : Sˣ := ⟨⟨u, hu⟩, ⟨↑u⁻¹, hu'⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  obtain ⟨β, eq⟩ := lift (τ.comp j.hom) (fun x => x.property)
  have e (x) : put (β x) = τ (j x) := DFunLike.congr_fun eq x
  refine ⟨S, i, j, v, β, CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl), rfl, ⟨?_, ?_⟩, e⟩
  · intro x y hxy
    exact Subtype.ext (h.inj ((e x).symm.trans ((congrArg put hxy).trans (e y))))
  · intro x hx
    have hj := h.unit (j x) ((e x) ▸ hx.map put)
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hj
    let z : W := ↑hx.unit⁻¹
    have hz : z * β x = 1 := hx.unit.inv_val
    have ez : put z = τ y := by
      apply left_inv_eq_right_inv (a := τ (j x))
      · rw [← e, ← map_mul, hz, map_one]
      · rw [← map_mul, hy, map_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨y, show τ y ∈ A from ez ▸ mem z⟩, Subtype.ext hy⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Carrier
