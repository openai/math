module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.TransferProblem.TemperTransfer
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.ConjFinite
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Chars
public import OAI.NumberTheory.Langlands.MGL.AdelicBasic

/-!
# Geometry of Poincaré transfer for GL
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare

open Set _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

section Detect

/-- Detection at a single place modulo center. In the application, archimedean. -/
def detect (v : Place F) :
    MGL n (Adele F) →* MGL n v.Comp ⧸ Subgroup.center (MGL n v.Comp) :=
  (QuotientGroup.mk' _).comp (MGL.eval v)

lemma detect_eq_one (v : Place F) (g : MGL n (Adele F)) :
    detect v g = 1 ↔ MGL.eval v g ∈ Subgroup.center (MGL n v.Comp) :=
  QuotientGroup.eq_one_iff _

lemma detect_eq_one_of_eval (v : Place F) {g : MGL n (Adele F)}
    (h : MGL.eval v g = 1) : detect v g = 1 := by
  rw [detect_eq_one, h]
  exact Subgroup.one_mem _

lemma detect_scalar (v : Place F) (t : Idele F) :
    detect v (MGL.scalar (Fin n) t) = 1 := by
  rw [detect_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar, MGL.eval,
    Matrix.GeneralLinearGroup.map_scalar]
  exact ⟨_, rfl⟩

lemma detect_rat (v : Place F) (a : MGL n F) :
    detect v (MGL.rat a) = 1 ↔ a ∈ Subgroup.center (MGL n F) := by
  constructor
  · intro h
    rw [detect_eq_one, Subgroup.mem_center_iff] at h
    refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
    have e : MGL.eval v (MGL.rat (b * a)) = MGL.eval v (MGL.rat (a * b)) := by
      rw [map_mul, map_mul, map_mul, map_mul]
      exact h _
    exact Units.ext (Matrix.ext fun i j ↦ (algebraMap F v.Comp).injective
      (congrArg (fun x ↦ x.val i j) e))
  · rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    rintro ⟨t, rfl⟩
    rw [MGL.rat, Matrix.GeneralLinearGroup.map_scalar]
    exact detect_scalar v _

end Detect

section FinitePlaces

/-- The product of the prescribed factors. -/
abbrev Pool (n : ℕ) (T : Finset (FinPlace F)) :=
  ∀ v : T, MGL n v.val.Comp

variable {T : Finset (FinPlace F)}

def poolProj (T : Finset (FinPlace F)) : MGL n (Adele F) →* Pool n T where
  toFun g v := MGL.eval v.val.toPlace g
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _

lemma list_prod_single {I M : Type} [Monoid M] (f : I → M) (i : I)
    (h : ∀ j, j ≠ i → f j = 1) (l : List I) (hl : l.Nodup) (hi : i ∈ l) :
    (l.map f).prod = f i := by
  induction l with
  | nil => cases hi
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | hi'
    · rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact h _ (by rintro rfl; contradiction)
    · rw [ih hl' hi', h a (by rintro rfl; contradiction), one_mul]

def poolIncVal (x : Pool n T) : MGL n (Adele F) :=
  (Finset.univ.toList.map fun v : T ↦ MGL.single v.val.toPlace (x v)).prod

lemma eval_poolIncVal (x : Pool n T) (v : T) :
    MGL.eval v.val.toPlace (poolIncVal x) = x v := by
  rw [poolIncVal, map_list_prod, List.map_map, list_prod_single _ v]
  · exact MGL.eval_single _ _
  · intro w hw
    exact MGL.eval_single_of_ne (fun h ↦ hw (Subtype.ext (Place.finite.inj h.symm))) _
  · exact Finset.nodup_toList _
  · exact Finset.mem_toList.mpr (Finset.mem_univ _)

def Outside (T : Finset (FinPlace F)) (v : Place F) : Prop :=
  ∀ w : T, v ≠ w.val.toPlace

lemma eval_poolIncVal_out (x : Pool n T) {v} (hv : Outside T v) :
    MGL.eval v (poolIncVal x) = 1 := by
  rw [poolIncVal, map_list_prod, List.map_map]
  refine List.prod_eq_one fun a ha ↦ ?_
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
  exact MGL.eval_single_of_ne (hv w) _

lemma place_or (T : Finset (FinPlace F)) (v : Place F) :
    (∃ w : T, v = w.val.toPlace) ∨ Outside T v :=
  or_iff_not_imp_left.mpr fun h w e ↦ h ⟨w, e⟩

def poolInc : Pool n T →* MGL n (Adele F) where
  toFun := poolIncVal
  map_one' := MGL.ext_eval fun v ↦ by
    rw [map_one]
    rcases place_or T v with ⟨w, rfl⟩|hv
    · exact eval_poolIncVal _ w
    · exact eval_poolIncVal_out _ hv
  map_mul' x y := MGL.ext_eval fun v ↦ by
    rw [map_mul]
    rcases place_or T v with ⟨w, rfl⟩|hv
    · simp only [eval_poolIncVal, Pi.mul_apply]
    · simp only [eval_poolIncVal_out _ hv, mul_one]

lemma eval_poolInc (x : Pool n T) (v : T) :
    MGL.eval v.val.toPlace (poolInc x) = x v :=
  eval_poolIncVal x v

lemma eval_poolInc_out (x : Pool n T) {v} (hv : Outside T v) :
    MGL.eval v (poolInc x) = 1 :=
  eval_poolIncVal_out x hv

lemma poolInc_mulSingle [DecidableEq T] (v : T) (x : MGL n v.val.Comp) :
    poolInc (Pi.mulSingle v x) = MGL.single v.val.toPlace x := by
  refine MGL.ext_eval fun u ↦ ?_
  rcases place_or T u with ⟨w, rfl⟩|hu
  · rw [eval_poolInc]
    by_cases h : w = v
    · subst w
      rw [Pi.mulSingle_eq_same, MGL.eval_single]
    · have h' : w.val.toPlace ≠ v.val.toPlace :=
        fun e ↦ h (Subtype.ext (Place.finite.inj e))
      rw [Pi.mulSingle_eq_of_ne h, MGL.eval_single_of_ne h']
  · rw [eval_poolInc_out _ hu, MGL.eval_single_of_ne (hu v)]

lemma continuous_poolInc : Continuous (poolInc (n := n) (T := T)) :=
  continuous_list_prod (f := fun v : T ↦ fun x : Pool n T ↦ MGL.single v.val.toPlace (x v))
    _ (fun v _ ↦ (MGL.continuous_single _).comp (continuous_apply v))

def poolZ (t : ∀ v : T, v.val.Compˣ) : Idele F :=
  ∏ v : T, Idele.single v.val.toPlace (t v)

lemma eval_poolZ (t : ∀ v : T, v.val.Compˣ) (v : T) :
    Idele.eval v.val.toPlace (poolZ t) = t v := by
  rw [poolZ, map_prod, Finset.prod_eq_single v]
  · exact Idele.single_same _ _
  · intro w _ hw
    exact Idele.single_of_ne (fun h ↦ hw (Subtype.ext (Place.finite.inj h.symm))) _
  · exact fun h ↦ absurd (Finset.mem_univ v) h

lemma eval_poolZ_out (t : ∀ v : T, v.val.Compˣ) {v} (hv : Outside T v) :
    Idele.eval v (poolZ t) = 1 := by
  rw [poolZ, map_prod]
  exact Finset.prod_eq_one fun w _ ↦ Idele.single_of_ne (hv w) _

def poolCut (T : Finset (FinPlace F)) (t : Idele F) : Idele F :=
  poolZ (fun v : T ↦ Idele.eval v.val.toPlace t)

lemma eval_scalar (v : Place F) (t : Idele F) :
    MGL.eval v (MGL.scalar (Fin n) t) = MGL.scalar (Fin n) (Idele.eval v t) :=
  Matrix.GeneralLinearGroup.map_scalar _ _

lemma poolProj_scalar_apply (t : Idele F) (v : T) :
    poolProj T (MGL.scalar (Fin n) t) v = MGL.scalar (Fin n) (Idele.eval v.val.toPlace t) :=
  eval_scalar _ _

lemma scalar_poolCut (t : Idele F) :
    MGL.scalar (Fin n) (poolCut T t) = poolInc (poolProj T (MGL.scalar (Fin n) t)) := by
  refine MGL.ext_eval fun v ↦ ?_
  rw [eval_scalar, poolCut]
  rcases place_or T v with ⟨w, rfl⟩|hv
  · rw [eval_poolZ, eval_poolInc, poolProj_scalar_apply]
  · rw [eval_poolZ_out _ hv, map_one, eval_poolInc_out _ hv]

end FinitePlaces

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare
