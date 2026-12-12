module

public import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeFinite
public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm
import OAI.NumberTheory.Transcendence.Arith.Adele.Global

/-!
# Base change by norm, restriction by idèle inclusion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Hecke

open Filter NumberField Place

variable {K L M : Type*} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M] (i : K →+* L)

section Norm
variable (ψ : Hecke K)

/-- Base change by norm. -/
def baseChange : Hecke L where
  toChar := ψ.toChar.comp _ (Idele.continuous_normMap i)
  principal x := by
    let := i.toAlgebra
    change ψ (Idele.normMap (algebraMap K L) (Idele.diag x)) = 1
    rw [Idele.normMap_diag, apply_diag]

@[simp] lemma baseChange_apply (x) :
    ψ.baseChange i x = ψ (Idele.normMap i x) := rfl

def baseChangeHom : Hecke K →* Hecke L where
  toFun := baseChange i
  map_one' := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl

lemma baseChange_id : ψ.baseChange (RingHom.id K) = ψ := by ext; simp

lemma baseChange_comp (j : L →+* M) :
    ψ.baseChange (j.comp i) = (ψ.baseChange i).baseChange j := by
  ext; simp [Idele.normMap_comp]

lemma baseChange_eq_one :
    ψ.baseChange i = 1 ↔ (Idele.normMap i).range ≤ ψ.ker := by
  constructor
  · rintro h _ ⟨x,rfl⟩; exact DFunLike.congr_fun h x
  · intro h; exact ext fun x => h ⟨x,rfl⟩

variable {i}

lemma component_baseChange {v : Place K} {w : Place L} (h : w.comap i = v) (x) :
    (ψ.baseChange i).component w x = ψ.component v (normMap h x) := by
  rw [component_apply, component_apply, baseChange_apply, Idele.normMap_single h]

lemma parity_baseChange {v : InfinitePlace K} {w : InfinitePlace L}
    (h : (Place.inf w).comap i = .inf v) (hw : w.IsReal) :
    (ψ.baseChange i).parity w = ψ.parity v := by
  rw [parity, component_baseChange ψ h, component_inf, Infinity.sign_normMap, Infinity.sign_neg_one hw]
  simp

variable {ψ} {v : FinPlace K} {w : FinPlace L}

lemma Unramified.baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).Unramified w := by
  subst v
  apply unramified_iff.mpr
  intro x hx
  rw [component_baseChange ψ (comap_fin i w)]
  exact unramified_iff.mp h _ (by rw [FinPlace.ord_normMap, hx, mul_zero])

lemma Unramified.euler_baseChange (h : ψ.Unramified v) (he : w.comap i = v) :
    (ψ.baseChange i).euler w = ψ.euler v ^ w.relF i := by
  rw [(h.baseChange he).euler_eq]
  subst v
  rw [component_baseChange ψ (comap_fin i w), h.component_eq, FinPlace.ord_normMap]
  simp

end Norm

section Restrict
variable (ψ : Hecke L)

/-- Restriction along the idèle inclusion. -/
def restrictTo : Hecke K where
  toChar := ψ.toChar.comp _ (Idele.continuous_map i)
  principal := by simp

@[simp] lemma restrictTo_apply (x) :
    ψ.restrictTo i x = ψ (Idele.map i x) := rfl

lemma component_restrictTo (v : Place K) (x) :
    (ψ.restrictTo i).component v x =
    ∏ w : Above i v, ψ.component w.val (mapUnits w.property x) := by
  rw [component_apply, restrictTo_apply, Idele.map_single, map_prod]
  rfl

lemma restrictTo_equiv (e : K ≃+* L) :
    ψ.restrictTo e.toRingHom = ψ.baseChange e.symm.toRingHom := by
  ext; rw [restrictTo_apply, baseChange_apply, Idele.map_equiv]

lemma component_restrictTo_fin (v : FinPlace K) (x) :
    (ψ.restrictTo i).component (fin v) x =
    ∏ w : FinPlace.Above i v, ψ.component (fin w.val)
      (mapUnits ((comap_fin i w.val).trans (congrArg fin w.property)) x) := by
  rw [component_restrictTo, ← (FinPlace.aboveEquiv i v).prod_comp]
  rfl

variable {ψ} {v : FinPlace K}

lemma unramified_restrictTo (h : ∀ w : FinPlace.Above i v, ψ.Unramified w.val) :
    (ψ.restrictTo i).Unramified v := by
  apply unramified_iff.mpr
  intro x hx
  rw [component_restrictTo_fin]
  exact Finset.prod_eq_one fun w _ =>
    unramified_iff.mp (h w) _ (by rw [FinPlace.ord_mapUnits, hx, mul_zero])

lemma euler_restrictTo (h : ∀ w : FinPlace.Above i v, ψ.Unramified w.val) :
    (ψ.restrictTo i).euler v = ∏ w : FinPlace.Above i v, ψ.euler w.val ^ w.val.relE i := by
  rw [(unramified_restrictTo i h).euler_eq, component_restrictTo_fin]
  apply Finset.prod_congr rfl
  intro w _
  rw [(h w).component_eq, FinPlace.ord_mapUnits]
  simp

end Restrict

lemma restrictTo_baseChange (L : Type*) [Field L] [NumberField L] [Algebra K L] (ψ : Hecke K) :
    (ψ.baseChange (algebraMap K L)).restrictTo (algebraMap K L) = ψ ^ Module.finrank K L := by
  ext; simp [Idele.normMap_map]

end OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
