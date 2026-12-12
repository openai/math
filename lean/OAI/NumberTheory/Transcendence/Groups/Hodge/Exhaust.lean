module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Regular

/-!
# Exhaustive pseudo-bigrading

If the bigraded eigenspaces span, the Hodge torus operators automatically
give a regular homomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

theorem regular_hodgeChar (i : ℤ × ℤ) : Regular (hodgeChar i) := by
  apply Regular.congr (g := hodgeChar i) (f := fun t : HT =>
    ((t.1 ^ i.1 : ℂˣ) : ℂ) * ((t.2 ^ i.2 : ℂˣ) : ℂ))
  · fun_prop
  · simp [hodgeChar_apply]

variable {n : Type} [DecidableEq n] [Fintype n]

def Exhausts (T : HT → GL n ℂ) : Prop :=
  ⨆ i, hodgeSpace T i = ⊤

variable {T : HT → GL n ℂ}

namespace Exhausts

@[elab_as_elim]
theorem induction (h : Exhausts T) {motive : (n → ℂ) → Prop} (x : n → ℂ)
    (mem : ∀ i v, v ∈ hodgeSpace T i → motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) :
    motive x :=
  Submodule.iSup_induction (motive := motive) _ (show x ∈ ⨆ i, hodgeSpace T i by rw [h]; trivial)
    mem (mem 0 0 (zero_mem _)) add

theorem ext {m : Type*} (h : Exhausts T) {A B : Matrix m n ℂ}
    (hh : ∀ i v, v ∈ hodgeSpace T i → A *ᵥ v = B *ᵥ v) :
    A = B := by
  rw [ext_iff_mulVec]
  intro v
  exact h.induction v hh (fun _ _ h₁ h₂ => by rw [mulVec_add, mulVec_add, h₁, h₂])

theorem one (h : Exhausts T) : T 1 = 1 := by
  apply Units.ext
  exact h.ext fun i v hv => by rw [mem_hodgeSpace.mp hv, map_one, one_smul, Units.val_one, one_mulVec]

theorem mul (h : Exhausts T) (x y : HT) : T (x * y) = T x * T y := by
  apply Units.ext
  refine h.ext fun i v hv => ?_
  have e := mem_hodgeSpace.mp hv
  rw [e, map_mul, Units.val_mul, ← mulVec_mulVec, e, mulVec_smul, e,
    smul_smul, mul_comm (hodgeChar i x)]

def hom (h : Exhausts T) : HT →* GL n ℂ where
  toFun := T
  map_one' := h.one
  map_mul' := h.mul

theorem inv (h : Exhausts T) (x : HT) : T (x⁻¹) = (T x)⁻¹ := map_inv h.hom x

theorem regular (h : Exhausts T) : Regular T := by
  have hr (v : n → ℂ) : Regular fun t => (T t).val *ᵥ v := by
    refine h.induction v ?_ ?_
    · intro i v hv
      simp_rw [mem_hodgeSpace.mp hv]
      exact (regular_hodgeChar _).smul regular_const
    · intro v w hv hw
      simp_rw [mulVec_add]
      exact hv.add hw
  have hv : Regular fun t => (T t).val := by
    refine regular_matrix fun i j => ?_
    simpa using (regular_apply i).comp' (hr (Pi.single j 1))
  rw [regular_units_iff]
  exact ⟨hv, by simp_rw [← h.inv]; exact hv.comp regular_inv⟩

end Exhausts

/-- The Hodge pieces span the Betti space. -/
abbrev RSys.Exhausts {K : IntermediateField ℚ ℂ} {I : Type*}
    (X : RSys K I n) (h : HT → I) : Prop :=
  Groups.Exhausts (fun t => X.T (h t))

open scoped ComplexOrder in
theorem hodgeChar_injective : Function.Injective hodgeChar := by
  intro i j e
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  have hi := (zpow_right_strictMono₀ (show (1 : ℂ) < t from one_lt_two)).injective
  apply Prod.ext
  · apply hi
    simpa [hodgeChar_apply] using DFunLike.congr_fun e (t,1)
  · apply hi
    simpa [hodgeChar_apply] using DFunLike.congr_fun e (1,t)

theorem linearIndependent_hodgeChar :
    LinearIndependent ℂ (fun i => ⇑(hodgeChar i)) :=
  (linearIndependent_monoidHom HT ℂ).comp _ hodgeChar_injective

theorem iSupIndep_hodgeSpace (T : HT → GL n ℂ) : iSupIndep (hodgeSpace T) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h i hi
  ext k
  refine linearIndependent_iff'.mp linearIndependent_hodgeChar s (fun j => v j k) ?_ i hi
  ext t
  rw [Finset.sum_apply, Pi.zero_apply]
  have e : ∑ j ∈ s, (T t).val.mulVecLin (v j) = 0 := by rw [← map_sum, h, map_zero]
  have := congrFun e k
  rw [Finset.sum_apply, Pi.zero_apply] at this
  refine (Finset.sum_congr rfl fun j hj => ?_).trans this
  rw [mulVecLin_apply, mem_hodgeSpace.mp (hv j hj)]
  exact mul_comm _ _

theorem finite_hodgeSpace (T : HT → GL n ℂ) :
    Set.Finite {i | hodgeSpace T i ≠ ⊥} := by
  let := (iSupIndep_hodgeSpace T).fintypeNeBotOfFiniteDimensional
  change Finite {i // hodgeSpace T i ≠ ⊥}
  infer_instance

theorem Exhausts.isInternal (h : Exhausts T) :
    DirectSum.IsInternal (hodgeSpace T) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_hodgeSpace T, h⟩

variable {m : Type} [DecidableEq m] [Fintype m] {S : HT → GL m ℂ}

theorem sum_mem_hodgeSpace {v : n → ℂ} {w : m → ℂ} {i : ℤ × ℤ}
    (hv : v ∈ hodgeSpace T i) (hw : w ∈ hodgeSpace S i) :
    Sum.elim v w ∈ hodgeSpace (fun t => glSum (T t, S t)) i := by
  refine mem_hodgeSpace.mpr fun t => ?_
  rw [glSum_val, fromBlocks_mulVec]
  simp [mem_hodgeSpace.mp hv, mem_hodgeSpace.mp hw]
  ext (_|_) <;> rfl

theorem Exhausts.sum (h : Exhausts T) (h' : Exhausts S) :
    Exhausts (fun t => glSum (T t, S t)) := by
  apply top_unique
  intro v _
  have e : v = Sum.elim (v ∘ Sum.inl) 0 + Sum.elim (0 : n → ℂ) (v ∘ Sum.inr) := by
    ext (_|_) <;> simp
  rw [e]
  apply add_mem
  · refine h.induction (v ∘ Sum.inl)
      (fun i _ hx => Submodule.mem_iSup_of_mem i (sum_mem_hodgeSpace hx (zero_mem _))) ?_
    intro a b ha hb
    rw [show Sum.elim (a + b) (0 : m → ℂ) = Sum.elim a 0 + Sum.elim b 0 by
      ext (_|_) <;> simp]
    exact add_mem ha hb
  · refine h'.induction (v ∘ Sum.inr)
      (fun i _ hx => Submodule.mem_iSup_of_mem i (sum_mem_hodgeSpace (zero_mem _) hx)) ?_
    intro a b ha hb
    rw [show Sum.elim (0 : n → ℂ) (a + b) =
      Sum.elim (0 : n → ℂ) a + Sum.elim (0 : n → ℂ) b by ext (_|_) <;> simp]
    exact add_mem ha hb

end OAI.NumberTheory.Transcendence.Groups
