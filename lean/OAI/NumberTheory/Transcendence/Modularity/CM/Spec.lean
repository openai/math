module

public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import OAI.NumberTheory.Transcendence.Modularity.Aut.NF
public import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Arith Arith.Local Filter Matrix

variable {K : IntermediateField ℚ ℂ} {p : Nat.Primes}

/-- Imaginary quadratic, encoded on the Galois side. -/
structure Imag (K : IntermediateField ℚ ℂ) : Prop where
  index : (GK K).index = 2
  nonreal : conjQ ∉ GK K

namespace Imag

variable (k : Imag K) {g : GQ}
include k

lemma left : conjQ * g ∈ GK K ↔ g ∉ GK K := by
  simp [Subgroup.mul_mem_iff_of_index_two k.index, k.nonreal]

lemma right : g * conjQ ∈ GK K ↔ g ∉ GK K := by
  simp [Subgroup.mul_mem_iff_of_index_two k.index, k.nonreal]

lemma both : conjQ * g * conjQ ∈ GK K ↔ g ∈ GK K := by
  rw [k.right, k.left, not_not]

/-! ### Explicit rank-two matrix formulas for induction from a character -/

variable {A : Type*} [CommRing A] (C : GK K →* Aˣ)

open Classical in
omit k in
/-- Extend by zero. -/
def coeff (g : GQ) : A :=
  if h : g ∈ GK K then (C ⟨g,h⟩).val else 0

omit k in
lemma coeff_mul_left {g : GQ} (hg : g ∈ GK K) (h : GQ) :
    coeff C (g * h) = coeff C g * coeff C h := by
  unfold coeff
  simp only [dite_eq_left hg]
  split_ifs with hgh hh hh
  · exact congrArg Units.val (map_mul C ⟨g,hg⟩ ⟨h,hh⟩)
  · exact (hh (((GK K).mul_mem_cancel_left hg).mp hgh)).elim
  · exact (hgh ((GK K).mul_mem hg hh)).elim
  · simp

lemma coeff_mul (g h : GQ) : coeff C (g*h) =
    coeff C g * coeff C h + coeff C (g*conjQ) * coeff C (conjQ*h) := by
  by_cases hg : g ∈ GK K
  · have : coeff C (g*conjQ) = 0 := by simp [coeff, k.right, hg]
    rw [this, zero_mul, add_zero, coeff_mul_left _ hg]
  · have : coeff C g = 0 := by simp [coeff, hg]
    rw [this, zero_mul, zero_add, ← coeff_mul_left _ (k.right.mpr hg)]
    rw [mul_assoc, ← mul_assoc conjQ, conjQ_mul_self, one_mul]

omit k in
def cs : Fin 2 → GQ := ![1,conjQ]

/-- Induced-character representation in the basis of cosets represented by
one and complex conjugation. -/
def induced (k : Imag K) (C : GK K →* Aˣ) : GR GQ A :=
  MonoidHom.toHomUnits {
    toFun := fun g => Matrix.of fun i j => coeff C (cs i * g * cs j)
    map_one' := by
      have hc : coeff C 1 = 1 := by
        rw [coeff, dite_eq_left ((GK K).one_mem)]
        exact congrArg Units.val (map_one C)
      have hn : coeff C conjQ = 0 := by simp [coeff,k.nonreal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cs,hc,hn]
    map_mul' := by
      intro g h
      ext i j
      simpa only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, cs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        mul_one, one_mul, mul_assoc] using
        k.coeff_mul C (cs i * g) (h * cs j)
  }

lemma induced_apply (g : GQ) (i j : Fin 2) :
    k.induced C g i j = coeff C (cs i * g * cs j) := rfl

lemma induced_val_mem (hg : g ∈ GK K) :
    (k.induced C g).val =
      !![(C ⟨g,hg⟩).val,0;0,(C ⟨_,k.both.mpr hg⟩).val] := by
  ext i j
  rw [induced_apply]
  fin_cases i <;> fin_cases j <;> simp [cs,coeff,k.both,k.left,k.right,hg]

lemma induced_val_notMem (hg : g ∉ GK K) :
    (k.induced C g).val =
      !![0,(C ⟨_,k.right.mpr hg⟩).val; (C ⟨_,k.left.mpr hg⟩).val,0] := by
  ext i j
  rw [induced_apply]
  fin_cases i <;> fin_cases j <;> simp [cs,coeff,k.both,k.left,k.right,hg]

lemma induced_val_conjQ : (k.induced C conjQ).val = !![0,1;1,0] := by
  rw [induced_val_notMem _ _ k.nonreal]
  simp only [show (⟨_,k.right.mpr k.nonreal⟩ : GK K) = 1 from
    Subtype.ext conjQ_mul_self, map_one, Units.val_one]

lemma map_induced {B : Type*} [CommRing B] (f : A →+* B) :
    (k.induced C).map f =
      k.induced ((Units.map f.toMonoidHom).comp C) := by
  refine GR.ext (fun g i j => ?_)
  rw [GR.map_apply_apply, induced_apply, induced_apply, coeff, coeff]
  split
  · rfl
  · exact map_zero f

lemma continuous_induced [NumberField K] [TopologicalSpace A] (h : Continuous C) :
    Continuous (k.induced C) := by
  have hc : Continuous (coeff C) := by
    refine continuous_iff_continuousAt.mpr fun g => ?_
    by_cases hg : g ∈ GK K
    · apply ContinuousOn.continuousAt _ ((isOpen_GK K).mem_nhds hg)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (Units.continuous_val.comp h).congr
        (fun x => by rw [Set.domRestrict_apply, coeff, dite_eq_left x.prop]; rfl)
    · apply ContinuousOn.continuousAt _ ((isClosed_GK K).isOpen_compl.mem_nhds hg)
      exact (continuousOn_const (c := (0 : A))).congr (fun x hx => by rw [coeff,dite_eq_right (show x ∉ GK K from hx)])
  rw [GR.continuous_iff]
  exact fun i j => hc.comp ((continuous_const.mul continuous_id).mul continuous_const)

lemma tr_induced_mem (hg : g ∈ GK K) :
    (k.induced C).tr g =
      (C ⟨g,hg⟩).val + (C ⟨_,k.both.mpr hg⟩).val := by
  simp [GR.tr, induced_val_mem k C hg]

lemma tr_induced_notMem (hg : g ∉ GK K) :
    (k.induced C).tr g = 0 := by
  simp [GR.tr, induced_val_notMem k C hg]

lemma det_induced_mem (hg : g ∈ GK K) :
    (k.induced C).det g = C ⟨g,hg⟩ * C ⟨_,k.both.mpr hg⟩ := by
  apply Units.ext
  simp [GR.det_apply, induced_val_mem k C hg, det_fin_two]

lemma det_induced_notMem (hg : g ∉ GK K) :
    (k.induced C).det g = -C ⟨_,Subgroup.sq_mem_of_index_two k.index g⟩ := by
  have e : (⟨_,k.right.mpr hg⟩ : GK K) * ⟨_,k.left.mpr hg⟩ =
      ⟨_,Subgroup.sq_mem_of_index_two k.index g⟩ := by
    apply Subtype.ext
    change g * conjQ * (conjQ * g) = g^2
    rw [mul_assoc, ← mul_assoc conjQ, conjQ_mul_self, one_mul, sq]
  apply Units.ext
  rw [← e, map_mul]
  simp [GR.det_apply, induced_val_notMem k C hg, det_fin_two]

end Imag

/-! ### CM seed -/

/-- A lift with prescribed behavior on inertia away from p. -/
structure Adapted (c : GK K →* (kBar p)ˣ) (R : Finset Nat.Primes)
    (C : GK K →* (OBar p)ˣ) : Prop where
  continuous : Continuous C
  reduces (g) : IsLocalRing.residue _ (C g).val = (c g).val
  local_rule (q : Nat.Primes) (hq : q ≠ p) (ι : qbar →+* Qpbar q) :
    (∀ g ∈ inertiaAt K ι, C g ^ 3 = 1 ∨ C g ^ 3 = -1) ∧
    ((∃ g ∈ inertiaAt K ι, C g ^ 3 ≠ 1) ↔ q ∈ R)

/-- CM seed input (assembly node). -/
class Seed : Prop where
  exists_lift {p : Nat.Primes} (hp : p.val = 2)
      {K : IntermediateField ℚ ℂ} [NumberField K] (k : Imag K)
      (c : GK K →* (kBar p)ˣ) (hc : Continuous c) (h3 : ∀ g, c g ^ 3 = 1)
      (R : Finset Nat.Primes) :
    ∃ C, Adapted c R C ∧ ∃ f : NF 0, ∀ᶠ q : Nat.Primes in cofinite,
      ιp p ((k.induced C).tr (FrobQ q)).val = f.T q ∧
      ιp p ((k.induced C).det (FrobQ q)).val.val = q * f.S q

end OAI.NumberTheory.Transcendence.Modularity.CM
