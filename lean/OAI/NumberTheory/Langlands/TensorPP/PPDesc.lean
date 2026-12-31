module

public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor

/-!
# Descend cylinders through a quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TensorPP

open scoped Ac

variable {C : Ac} [Tensor C] {P Q : RawPP C} (T : TensorPP P)

/-- Descend cylinders through a quotient respecting cylinder equality. -/
theorem exists_desc (f : P.Hom Q) (hf : f.Surjective)
    (h : ∀ (Y : C) ⦃X⦄ ⦃p q : P.pred X⦄,
      f p = f q → f (T.cyl Y p) = f (T.cyl Y q)) :
    ∃ U : TensorPP Q, T.Compat U f := by
  have aux (Y : C) : ∃ k : Q.Hom (Q.pull (tRight Y)),
      ∀ {X} (p : P.pred X), k (f p) = f (T.cyl Y p) :=
    ((f.pull (tRight Y)).comp (T.cylHom Y)).exists_descend f hf (h Y)
  choose k hk using aux
  let c (Y : C) {X} (p : Q.pred X) : Q.pred (X ⊗ₒ Y) := k Y p
  have hc (Y : C) {X} (p : P.pred X) : c Y (f p) = f (T.cyl Y p) := hk Y p
  let U : TensorPP Q :=
    { cyl := c
      cyl_top := fun Y _ => (k Y).app_top
      cyl_bot := fun Y _ => (k Y).app_bot
      cyl_sup := fun Y => (k Y).app_sup
      cyl_inf := fun Y => (k Y).app_inf
      cyl_map := fun Y => (k Y).app_map
      cyl_pre := fun Y => (k Y).app_pre
      cyl_nat := by
        intro X Y Y' g q
        obtain ⟨p, rfl⟩ := hf q
        rw [hc, hc, ← f.app_map]
        exact f.mono (T.cyl_nat g p)
      cyl_assoc := by
        intro X q Y Z
        obtain ⟨p, rfl⟩ := hf q
        rw [hc, hc, hc, ← f.app_map, T.cyl_assoc]
      cyl_unit := by
        intro X q
        obtain ⟨p, rfl⟩ := hf q
        rw [hc, ← f.app_map, T.cyl_unit] }
  exact ⟨U, fun Y _ p => (hc Y p).symm⟩

end OAI.NumberTheory.Langlands.TensorPP
