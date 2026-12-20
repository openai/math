module

public import OAI.NumberTheory.ShaAV.Selmer.Infinite
import OAI.NumberTheory.ShaAV.Descent.Place

/-!
# Galois action on Selmer groups

More generally, functoriality for extension of number fields.
-/

public section

noncomputable section

namespace SAV.AbVar

open scoped TensorProduct
open Selmer

variable {k : Type} [Field k] (A : AbVar k)
  {K L M : Type}
  [Field K] [Algebra k K] [NumberField K]
  [Field L] [Algebra k L] [NumberField L]
  [Field M] [Algebra k M] [NumberField M]
  (n p : ℕ)

theorem resHn_mem_sel (f : Lift k K L) {x} (hx : x ∈ A.Sel K n) :
    A.resHn f n x ∈ A.Sel L n := by
  rw [mem_sel_iff] at hx
  rw [mem_sel_iff, toWC_res]
  exact A.res_mem_Sha f hx

/-- Restriction on Sel. -/
def resSel (φ : K →ₐ[k] L) : A.Sel K n →+ A.Sel L n :=
  ((A.resHn (Lift.of φ) n).comp (A.Sel K n).subtype).codRestrict _ fun x =>
    A.resHn_mem_sel n _ x.property

theorem resSel_val {φ : K →ₐ[k] L} (f : Lift k K L) (hf : f.base = φ) (x : A.Sel K n) :
    (A.resSel n φ x).val = A.resHn f n x.val := by
  rw [A.resHn_eq n f (Lift.of φ) hf]
  rfl

theorem resSel_id (x : A.Sel K n) : A.resSel n (AlgHom.id k K) x = x :=
  Subtype.ext ((A.resSel_val n (Lift.id k K) rfl x).trans (A.resHn_id _ _))

theorem resSel_comp (ψ : L →ₐ[k] M) (φ : K →ₐ[k] L) (x : A.Sel K n) :
    A.resSel n (ψ.comp φ) x = A.resSel n ψ (A.resSel n φ x) :=
  Subtype.ext ((A.resSel_val n ((Lift.of ψ).comp (Lift.of φ)) rfl x).trans (A.resHn_comp ..))

theorem resSel_transition (φ : K →ₐ[k] L) (i j : ℕ) (h : i ≤ j) :
    (A.resSel (p ^ j) φ).comp (A.transition K p i j h) =
      (A.transition L p i j h).comp (A.resSel (p ^ i) φ) :=
  AddMonoidHom.ext fun x => Subtype.ext ((A.incHn_res K (Lift.of φ) _ x.val).symm)

/-- Restriction on SelInf. -/
def resSelInf (φ : K →ₐ[k] L) : A.SelInf K p →+ A.SelInf L p :=
  AddCommGroup.DirectLimit.map (fun i => A.resSel (p ^ i) φ) (A.resSel_transition p φ)

theorem resSelInf_ofLevel (φ : K →ₐ[k] L) (i : ℕ) (x : A.Sel K (p ^ i)) :
    A.resSelInf p φ (A.ofLevel K p i x) = A.ofLevel L p i (A.resSel (p ^ i) φ x) := by
  exact AddCommGroup.DirectLimit.map_apply_of (f := A.transition K p) (f' := A.transition L p)
    (fun i => A.resSel (p ^ i) φ) (A.resSel_transition p φ) (i := i) x

theorem resSelInf_id (x : A.SelInf K p) : A.resSelInf p (AlgHom.id k K) x = x := by
  obtain ⟨i, y, rfl⟩ := A.exists_ofLevel K p x
  rw [resSelInf_ofLevel, resSel_id]

theorem resSelInf_comp (ψ : L →ₐ[k] M) (φ : K →ₐ[k] L) (x : A.SelInf K p) :
    A.resSelInf p (ψ.comp φ) x = A.resSelInf p ψ (A.resSelInf p φ x) := by
  obtain ⟨i, y, rfl⟩ := A.exists_ofLevel K p x
  rw [resSelInf_ofLevel, resSelInf_ofLevel, resSelInf_ofLevel, resSel_comp]

variable {A p}

theorem GaloisFormula.eq (σ : Gal(K/k)) {ρ} (h : A.GaloisFormula K p ρ) :
    ρ σ = A.resSelInf p σ.toAlgHom := by
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨i, x, rfl⟩ := A.exists_ofLevel K p z
  obtain ⟨y, hy, e⟩ := h σ (Lift.of σ.toAlgHom) rfl i x
  rw [resSelInf_ofLevel]
  exact e.trans (congrArg _ (Subtype.ext hy))

variable (A K p)

/-- Existence and uniqueness of the Galois action as characterized on cocycles. -/
theorem existsUnique_galoisFormula : ∃! ρ, A.GaloisFormula K p ρ := by
  let ρ : Gal(K/k) →* AddMonoid.End (A.SelInf K p) := {
    toFun σ := A.resSelInf p σ.toAlgHom
    map_one' := AddMonoidHom.ext (A.resSelInf_id p)
    map_mul' σ τ := AddMonoidHom.ext (A.resSelInf_comp p σ.toAlgHom τ.toAlgHom)
  }
  refine ⟨ρ, fun σ f hf i x => ⟨_, A.resSel_val (p ^ i) f hf x, A.resSelInf_ofLevel p _ i x⟩,
    fun ρ' (h : A.GaloisFormula K p ρ') => MonoidHom.ext fun σ => h.eq σ⟩

variable {K n} [CharZero k] [PowAPI]

theorem resSel_pointSel (hn : 0 < n) (φ : K →ₐ[k] L) (P : A.Point K) :
    A.resSel n φ (A.pointSel K hn P) = A.pointSel L hn (A.map φ P) :=
  Subtype.ext (((A.isKummer_pointSel K hn P).res (Lift.of φ)).unique
    (A.isKummer_pointSel L hn _))

variable {A p} [Fact p.Prime]

/-- Naturality of Kummer maps. -/
theorem KummerFormula.natural {κ κ'} (h : A.KummerFormula K p κ) (h' : A.KummerFormula L p κ')
    (φ : K →ₐ[k] L) (d : QpZp p) (P : A.Point K) :
    A.resSelInf p φ (κ (d ⊗ₜ[ℤ] P)) = κ' (d ⊗ₜ[ℤ] A.map φ P) := by
  obtain ⟨i, a, rfl⟩ := basic_gen d
  rw [← tensor_zsmul, ← tensor_zsmul, h.basic_tmul, h'.basic_tmul,
    resSelInf_ofLevel, resSel_pointSel, map_zsmul]

end SAV.AbVar
