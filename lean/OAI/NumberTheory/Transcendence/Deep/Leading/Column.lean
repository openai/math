module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Mixed

/-!
# Splitting into Deligne columns

Splitting used for leading terms. Since the Hodge filtrations start
at zero, only columns indexed by natural numbers matter.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Leading
open Cell hiding X
open Groups Geo

variable {K : Type} [Field K] (s : K →+* ℂ)
variable (X : Cell (SchFT K)) (i : ℤ)

def column (p : ℕ) : Submodule ℂ (X.HB (Sp.pt s) ℂ i) :=
  deligneColumn (X.W s ℂ i) (X.F s i) (X.barF s i) p

variable [Mixed]

lemma internal : DirectSum.IsInternal (column s X i) := by
  let h := X.isOpposed s i
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact h.internal_column.submodule_iSupIndep.comp Nat.cast_injective
  · apply top_unique
    rw [← h.internal_column.submodule_iSup_eq_top]
    refine iSup_le fun p => ?_
    by_cases hp : 0 ≤ p
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hp
      exact le_iSup (column s X i) n
    · have he := (h.column_eq_bot p).mpr
        ((X.F_eq_top s i (by omega : p ≤ 0)).trans
          (X.F_eq_top s i (by omega : p+1 ≤ 0)).symm)
      rw [he]
      exact bot_le

omit [Mixed] in
lemma column_le (p : ℕ) : column s X i p ≤ X.F s i p :=
  deligneColumn_le_F ..

lemma column_eq (p : ℕ) (h : ∀ a, i - X.deg a ≤ p) :
    column s X i p = X.F s i p := by
  have he : X.F s i ((p : ℤ)+1) = ⊥ := X.F_eq_bot_of_lt s i
    (fun a => by specialize h a; omega)
  simpa [column,he] using (X.isOpposed s i).column_sup p

omit [Mixed] in
lemma column_maps (Y : Cell (SchFT K)) (j : ℤ)
    (f : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Y.HB (Sp.pt s) ℂ j)
    (hf : MapsHodge s s f) (p : ℕ) :
    ∀ x ∈ column s X i p, f x ∈ column s Y j p :=
  fun x hx => hf.map_column p ⟨x,hx,rfl⟩

end OAI.NumberTheory.Transcendence.Deep.Leading
