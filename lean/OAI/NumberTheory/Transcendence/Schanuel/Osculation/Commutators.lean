module

public import OAI.NumberTheory.Transcendence.Schanuel.Osculation.Operators
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Shared.FilterAverage
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Finite tests for osculation

Following §M of the Schanuel manuscript, use iterated commutators with multiplication to
bound the differential order of a rational-linear operator. The highest commutators
satisfy the same row constraints as the operator. When the row constraints detect
scalars, subtracting a linear combination of connection words lowers the order.

Linear compactness then gives `TestFamily.finite_force`. At a fixed input, finitely many
constraints suffice to force the constant coefficient of the output into any subspace
containing the corresponding outputs of the connection words.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries

variable {K : IntermediateField ℚ ℂ}
variable {n : Type*}

local notation "A" => PowerSeries K
local notation "B" => PowerSeries ℂ

def scalarOp (a : A) : Module.End ℚ (n → A) := a • LinearMap.id

def mulComm (a : A) : Operator K n →ₗ[B] Operator K n where
  toFun T := T.comp (scalarOp a) - lift a • T
  map_add' T S := by rw [LinearMap.add_comp, smul_add, add_sub_add_comm]
  map_smul' b T := by rw [RingHom.id_apply,LinearMap.smul_comp, smul_sub, smul_comm b (lift a)]

lemma mulComm_def (a : A) (T : Operator K n) (v) : mulComm a T v = T (a • v) - lift a • T v := rfl

lemma mulComm_comm (a b : A) (T : Operator K n) :
    mulComm a (mulComm b T) = mulComm b (mulComm a T) := by
  apply LinearMap.ext; intro v
  simp only [mulComm_def, smul_sub, smul_comm b a, smul_comm (lift b) (lift a)]
  abel

def iterComm : List A → Module.End B (Operator K n)
  | [] => LinearMap.id
  | a :: w => (mulComm a).comp (iterComm w)

lemma iterComm_cons (a : A) (w) (T : Operator K n) : iterComm (a :: w) T = mulComm a (iterComm w T) := rfl

lemma iterComm_append (u w : List A) (T : Operator K n) :
    iterComm (u ++ w) T = iterComm u (iterComm w T) := by
  induction u with
  | nil => rfl
  | cons => simp_all [iterComm_cons]

lemma iterComm_perm {u w : List A} (h : u.Perm w) (T : Operator K n) : iterComm u T = iterComm w T := by
  induction h with
  | nil => rfl
  | cons => rw [iterComm_cons, iterComm_cons, ‹iterComm _ T = _›]
  | swap => exact mulComm_comm _ _ _
  | trans _ _ i j => exact i.trans j

lemma iterComm_mulComm (u : List A) (a) (T : Operator K n) :
    iterComm u (mulComm a T) = mulComm a (iterComm u T) := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [iterComm_cons, ih, mulComm_comm, iterComm_cons]

/-- Operators of order strictly less than p. -/
def orderLT (p : ℕ) : Submodule B (Operator K n) where
  carrier := {T | ∀ w : List A, w.length = p → iterComm w T = 0}
  zero_mem' _ _ := map_zero _
  add_mem' h g w len := by rw [map_add, h w len, g w len, add_zero]
  smul_mem' c T h w len := by rw [map_smul, h w len, smul_zero]

lemma in_zero (T : Operator K n) : T ∈ orderLT 0 ↔ T = 0 :=
  ⟨fun h => h [] rfl, fun h => h ▸ Submodule.zero_mem _⟩

lemma orderLT_succ (T : Operator K n) (p : ℕ) :
    T ∈ orderLT (p+1) ↔ ∀ a : A, mulComm a T ∈ orderLT p := by
  constructor
  · intro h a w l; rw [iterComm_mulComm]; exact h (a :: w) (by simp [l])
  · rintro h (_|⟨a,w⟩) l
    · simp at l
    rw [iterComm_cons, ← iterComm_mulComm]; exact h a w (by simpa using l)

lemma orderLT_one (T : Operator K n) :
    T ∈ orderLT 1 ↔ ∀ a : A, mulComm a T = 0 := by
  rw [orderLT_succ]
  simp_rw [in_zero]

lemma top_mem {T : Operator K n} {w : List A} {p : ℕ} (h : T ∈ orderLT (p+1))
    (l : w.length = p) : iterComm w T ∈ orderLT 1 := by
  apply (orderLT_one _).2
  intro a; exact h (a :: w) (by simp [l])

lemma mulComm_zero (a : A) (T : Operator K n) :
    mulComm a T = 0 ↔ ∀ v, T (a • v) = lift a • T v := by
  rw [LinearMap.ext_iff]
  simp [mulComm_def, sub_eq_zero]

lemma mulComm_add (a b : A) (T : Operator K n) :
    mulComm (a+b) T = mulComm a T + mulComm b T := by
  apply LinearMap.ext; intro v
  simp [mulComm_def, add_smul, add_sub_add_comm]

lemma mulComm_mul (a b : A) (T : Operator K n) (v) :
    mulComm (a*b) T v = mulComm a T (b • v) + lift a • mulComm b T v := by
  simp only [mulComm_def, mul_smul, smul_sub, map_mul]; abel

lemma mulComm_rich {S : Set A} (hit : ∀ k : K, ∃ a ∈ S, constantCoeff a = k)
    (T : Operator K n) (h : ∀ a ∈ S, mulComm a T = 0)
    (param : ∃ a : A, mulComm a T = 0 ∧ constantCoeff a = 0 ∧ coeff 1 a = 1)
    (a : A) : mulComm a T = 0 := by
  obtain ⟨t, inside, tz, tone⟩ := param
  have tdiv : t ∣ X := by
    obtain ⟨r,rfl⟩ := X_dvd_iff.mpr tz
    rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply] at tone
    have u : IsUnit r := by rw [isUnit_iff_constantCoeff, tone]; exact isUnit_one
    simpa using mul_dvd_mul_left X (u.dvd : r ∣ 1)
  apply LinearMap.ext; intro v; funext i
  suffices high : ∀ j : ℕ, X^j ∣ mulComm a T v i by
    exact (forall_coeff_eq_zero _).1 fun j =>
      (X_pow_dvd_iff.mp (high (j+1))) j (Nat.lt_succ_self _)
  intro j
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    obtain ⟨b,hb,hc⟩ := hit (constantCoeff a)
    obtain ⟨c,e⟩ := tdiv.trans (X_dvd_iff.mpr (show constantCoeff (a - b) = 0 by simp [hc]))
    rw [sub_eq_iff_eq_add] at e
    rw [e, mulComm_add, h _ hb, add_zero, mulComm_mul, inside, LinearMap.zero_apply,
      zero_add, Pi.smul_apply, smul_eq_mul, pow_succ']
    exact mul_dvd_mul (X_dvd_iff.mpr (by rw [← coeff_zero_eq_constantCoeff_apply,lift,coeff_map,coeff_zero_eq_constantCoeff_apply,tz,map_zero])) (ih _)

lemma mulComm_coord {ι : Type*} (c : Coords K n ι) (T : Operator K n)
    (d : T ∈ orderLT 2) (h : ∀ i, mulComm (coord c.z i) T = 0)
    (a : A) : mulComm a T = 0 := by
  refine mulComm_rich (S := Set.range C) ?_ T ?_ ⟨X, h none, by simp, by simp⟩ a
  · exact fun k => ⟨C k, Set.mem_range_self k, constantCoeff_C k⟩
  rintro _ ⟨b,rfl⟩
  apply LinearMap.ext; intro v
  let L : K →+ (n → B) :=
    { toFun := fun x => mulComm (C x) T v
      map_zero' := by simp [mulComm_def]
      map_add' := by intros; simp [mulComm_add] }
  have lift_smul (x : K) (y : n → B) : lift (C x) • y = x • y := by
    rw [lift, map_C]
    exact IsScalarTower.algebraMap_smul B x y
  let D : Derivation ℚ K (n → B) :=
    ⟨{ L with map_smul' := map_rat_smul L }, by show mulComm _ T v = _; simp [mulComm_def], by
      intro x y; show mulComm (C _) T v = _
      rw [map_mul, mulComm_mul,
        (mulComm_zero _ _).mp ((orderLT_one _).mp ((orderLT_succ _ _).mp d _) _) v,
        lift_smul, lift_smul, add_comm]; rfl⟩
  have hd : D = 0 := Fields.deriv_ext c.basis (fun i => by
    show mulComm (coord c.z (.some i)) T v = _
    rw [h]; rfl)
  exact DFunLike.congr_fun hd b

lemma orderLT_extend {α : Type*} (z : α → A) (p : ℕ) (T : Operator K n)
    (test : ∀ w : List α, w.length = p → iterComm (w.map z) T = 0)
    (ext : ∀ w : List A, w.length + 1 = p →
      (∀ i, mulComm (z i) (iterComm w T) = 0) → ∀ a, mulComm a (iterComm w T) = 0) :
    T ∈ orderLT p := by
  suffices h : ∀ (w : List A) (v : List α), w.length + v.length = p →
      iterComm (w ++ v.map z) T = 0 by
    intro w l
    simpa using h w [] (by simp [l])
  intro w
  induction w with
  | nil => intro v l; exact test _ (by simpa using l)
  | cons a w ih =>
    intro v l
    rw [List.length_cons] at l
    rw [List.cons_append, iterComm_cons]
    refine ext _ (by simp; omega) (fun i => ?_) _
    rw [iterComm_append, ← iterComm_mulComm]
    simpa only [List.map_cons, iterComm_append, iterComm_cons] using ih (i :: v) (by simp; omega)

lemma orderLT_coords {ι : Type*} (c : Coords K n ι) {p : ℕ} (T : Operator K n)
    (d : T ∈ orderLT (p+1))
    (h : ∀ w, List.length w = p → iterComm (w.map (coord c.z)) T = 0) :
    T ∈ orderLT p :=
  orderLT_extend _ _ _ h fun w l => mulComm_coord c _ (fun u j => by
    rw [← iterComm_append]; exact d _ (by rw [List.length_append]; omega))

lemma cube_sum (T : Operator K n) (v : n → A) (q : ℕ) (a : Fin q → A) :
    ∑ u, cubeRow a u • T (cubeInput v a u) = iterComm (List.ofFn a) T v := by
  induction q generalizing v with
  | zero => simp [cubeInput, cubeRow, iterComm]
  | succ q ih =>
    rw [List.ofFn_succ, iterComm_cons, mulComm_def, ← ih, ← ih,
      ← (Fin.consEquiv (fun _ : Fin (q+1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, Finset.smul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · apply Finset.sum_congr rfl; intro u _
      simp [cubeRow, cubeInput, Fin.prod_univ_succ, mul_comm (a 0), mul_smul]
    · apply Finset.sum_congr rfl; intro u _
      simp [cubeRow, cubeInput, Fin.prod_univ_succ, mul_smul]

lemma TestFamily.orderLT_of_all [Fintype n] {m : ℕ} (τ : TestFamily K n m) (T : Operator K n)
    (pass : ∀ u : τ.Test, u.holds T) : T ∈ orderLT (m+1) := by
  apply orderLT_extend (Subtype.val : τ.slopes → A)
  · intro w l
    obtain ⟨b,rfl⟩ : ∃ b : Fin (m+1) → τ.slopes, List.ofFn b = w := by
      rw [← l]; exact ⟨w.get, List.ofFn_get _⟩
    rw [List.map_ofFn]
    apply LinearMap.ext; intro v; rw [← cube_sum]
    exact pass (.cube v (Subtype.val ∘ b) (fun i => (b i).property))
  · intro w _ aux a
    obtain ⟨b,hb,h⟩ := τ.localParameter
    refine mulComm_rich τ.rich _ (fun a ha => aux ⟨a,ha⟩) ⟨-1-b, ?_, h⟩ a
    suffices mulComm (-1 : A) (iterComm w T) = 0 by
      have kb : mulComm b (iterComm w T) = 0 := aux ⟨b,hb⟩
      have ke := mulComm_add (-1-b) b (iterComm w T)
      rw [sub_add_cancel,this,kb,add_zero] at ke
      exact ke.symm
    simp [mulComm_zero]

def unit : Operator K n :=
  LinearMap.compLeft { toFun := lift, map_add' := map_add _, map_smul' := map_rat_smul lift } n

lemma unit_orderLT : (unit : Operator K n) ∈ orderLT 1 := by
  refine (orderLT_one _).mpr fun a => (mulComm_zero ..).mpr fun v => ?_
  funext i
  exact map_mul lift a (v i)

lemma mulComm_scalarOp (a b : A) (T : Operator K n) :
    mulComm b (T.comp (scalarOp a)) = (mulComm b T).comp (scalarOp a) := by
  apply LinearMap.ext
  intro v
  simp [mulComm_def, scalarOp, smul_comm a b]

lemma orderLT_scalarOp {p : ℕ} (a : A) {T : Operator K n} (h : T ∈ orderLT p) :
    T.comp (scalarOp a) ∈ orderLT p := by
  induction p generalizing T with
  | zero => rw [in_zero] at *; rw [h]; rfl
  | succ p ih =>
    rw [orderLT_succ] at h ⊢
    exact fun b => by rw [mulComm_scalarOp]; exact ih (h b)

variable {ι : Type*} (c : Coords K n ι)

lemma mulComm_op (T : Operator K n) (i : Option ι) (a b : A)
    (d : ∀ v, c.op i (a • v) = a • c.op i v + b • v) :
    mulComm a (T.comp (c.op i)) = (mulComm a T).comp (c.op i) + T.comp (scalarOp b) := by
  apply LinearMap.ext; intro v
  simp [mulComm_def, scalarOp, d]
  abel

lemma orderLT_op {p : ℕ} (T : Operator K n) (h : T ∈ orderLT p) (i) :
    T.comp (c.op i) ∈ orderLT (p+1) := by
  induction p generalizing T with
  | zero =>
    rw [in_zero] at h
    rw [h, LinearMap.zero_comp]; exact Submodule.zero_mem _
  | succ p ih =>
    rw [orderLT_succ]
    intro a
    obtain ⟨b,hb⟩ := c.deriv i a
    rw [mulComm_op c T i a b hb]
    exact Submodule.add_mem _ (ih _ ((orderLT_succ _ _).mp h _)) (orderLT_scalarOp _ h)

section
variable [DecidableEq ι]

lemma mulComm_coord_op (T : Operator K n) (i j) :
    mulComm (coord c.z j) (T.comp (c.op i)) =
      (mulComm (coord c.z j) T).comp (c.op i) + (if i = j then T else 0) := by
  by_cases h : i = j
  · subst j
    rw [mulComm_op c T i _ 1 (by simpa using c.self i), ite_eq_left rfl]
    congr 1; exact LinearMap.ext fun v => by simp [scalarOp]
  · rw [mulComm_op c T i _ 0 (by simpa using c.apart i j h), ite_eq_right h]
    congr 1; exact LinearMap.ext fun v => by simp [scalarOp]

lemma iterComm_op (T : Operator K n) (i) (v : List (Option ι)) :
    iterComm (v.map (coord c.z)) (T.comp (c.op i)) =
      (iterComm (v.map (coord c.z)) T).comp (c.op i) +
      v.count i • iterComm ((v.erase i).map (coord c.z)) T := by
  induction v with
  | nil => simp [iterComm]
  | cons j v ih =>
    rw [List.map_cons, iterComm_cons, ih, map_add, mulComm_coord_op, map_nsmul, iterComm_cons, List.count_cons]
    by_cases h : i = j
    · subst j
      rw [List.erase_cons_head, ite_eq_left rfl, ite_eq_left (by simp), add_nsmul, one_nsmul,
        add_assoc]
      by_cases mem : i ∈ v
      · have E : mulComm (coord c.z i) (iterComm ((v.erase i).map (coord c.z)) T) =
            iterComm (v.map (coord c.z)) T :=
          (iterComm_perm ((List.perm_cons_erase mem).map (coord c.z)) T).symm
        rw [E]
        abel
      · simp [List.count_eq_zero.mpr mem]
    · rw [List.erase_cons_tail (by simpa using Ne.symm h), ite_eq_right h, add_zero,
        ite_eq_right (by simpa using Ne.symm h), add_zero]
      rfl

end

namespace Coords

def wordOp (c : Coords K n ι) : List (Option ι) → Operator K n
  | [] => unit
  | i :: w => (c.wordOp w).comp (c.op i)

lemma word_append (u v) (x) :
    c.word (u ++ v) x = c.word u (c.word v x) := by
  induction u with
  | nil => rfl
  | cons => simp_all [word]

lemma wordOp_apply (w) (x) :
    c.wordOp w x = lift ∘ c.word w.reverse x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => simp [wordOp, ih, word_append, word]

lemma wordOp_orderLT (w) :
    c.wordOp w ∈ orderLT (w.length+1) := by
  induction w with
  | nil => exact unit_orderLT
  | cons i w ih => exact orderLT_op c _ ih _

lemma wordOp_diag (w) :
    ∃ k : ℕ, k ≠ 0 ∧ iterComm (w.map (coord c.z)) (c.wordOp w) = k • unit := by
  classical
  induction w with
  | nil => exact ⟨1, by simp, (one_nsmul _).symm⟩
  | cons i w ih =>
    obtain ⟨k,k0,eq⟩ := ih
    refine ⟨(i :: w).count i * k, mul_ne_zero
      (List.count_pos_iff.mpr (List.mem_cons_self ..)).ne' k0, ?_⟩
    rw [wordOp, iterComm_op,
      show iterComm ((i :: w).map (coord c.z)) (c.wordOp w) = 0 from wordOp_orderLT c w _ (by simp),
      LinearMap.zero_comp, zero_add, List.erase_cons_head,eq,mul_smul]

lemma wordOp_off (w v) (vl : List.length v = List.length w) (np : ¬v.Perm w) :
    iterComm (v.map (coord c.z)) (c.wordOp w) = 0 := by
  classical
  induction w generalizing v with
  | nil => simp at vl; simp [vl] at np
  | cons i w ih =>
    rw [wordOp, iterComm_op,
      show iterComm (v.map (coord c.z)) (c.wordOp w) = 0 from wordOp_orderLT c w _ (by simp [vl]),
      LinearMap.zero_comp, zero_add]
    by_cases mem : i ∈ v
    · have p := List.perm_cons_erase mem
      rw [ih _ (by simpa [vl] using p.length_eq.symm) (fun h => np (p.trans (h.cons i))), smul_zero]
    · simp [List.count_eq_zero.mpr mem]

end Coords

namespace TestFamily

variable [Fintype n] {m : ℕ} (τ : TestFamily K n m)

def clears : Submodule B (Operator K n) where
  carrier := {T | ∀ v r, (v,r) ∈ τ.eye → r ⬝ᵥ T v = 0}
  zero_mem' _ _ _ := dotProduct_zero _
  add_mem' f g v r e := by rw [LinearMap.add_apply,dotProduct_add,f _ _ e,g _ _ e,zero_add]
  smul_mem' _ _ f v r e := by rw [LinearMap.smul_apply, dotProduct_smul, f _ _ e, smul_zero]

lemma iterComm_clears (w : List A) {T} (h : T ∈ τ.clears) : iterComm w T ∈ τ.clears := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    intro v r e
    rw [iterComm_cons, mulComm_def, dotProduct_sub, dotProduct_smul, ih _ _ (τ.smul e a), ih _ _ e]
    simp

variable (det : τ.Detects)
include det

lemma scalar_hit {T} (h : T ∈ τ.clears) {p : ℕ} (d : T ∈ orderLT (p+1))
    {w : List (Option ι)} (len : w.length = p) :
    ∃ b : B, iterComm (w.map (coord c.z)) (T - b • c.wordOp w) = 0 := by
  obtain ⟨f,val⟩ := det _ (fun a => (mulComm_zero _ _).mp
      ((orderLT_one _).mp (top_mem d (by simp [len])) a)) (iterComm_clears τ (w.map (coord c.z)) h)
  obtain ⟨k,hk,diag⟩ := c.wordOp_diag w
  have uk : IsUnit (k : B) := by
    rw [isUnit_iff_constantCoeff,map_natCast]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hk)
  obtain ⟨b,e⟩ := (uk.dvd : (k : B) ∣ f)
  refine ⟨b, ?_⟩
  rw [map_sub,map_smul,diag,← Nat.cast_smul_eq_nsmul B,smul_smul,mul_comm,← e,sub_eq_zero]
  exact LinearMap.ext val

lemma forced [Finite ι] (R : Submodule B (Operator K n))
    (wordOp : ∀ w, List.length w ≤ m → c.wordOp w ∈ τ.clears ∧ c.wordOp w ∈ R)
    (p : ℕ) (small : p ≤ m+1) (T) (d : T ∈ orderLT p) (h : T ∈ τ.clears) :
    T ∈ R := by
  induction p generalizing T with
  | zero => rw [(in_zero _).mp d]; exact R.zero_mem
  | succ p ih =>
    let active (T : Operator K n) : Set (List (Option ι)) :=
      {w | w.length = p ∧ iterComm (w.map (coord c.z)) T ≠ 0}
    have finite (T) : (active T).Finite :=
      (Set.finite_range (List.ofFn (n := p))).subset (by
        rintro w ⟨wl,-⟩
        rw [← wl]; exact ⟨w.get,List.ofFn_get _⟩)
    revert d h
    refine (measure (fun x => (active x).ncard)).wf.induction
      (C := fun S => S ∈ orderLT (p+1) → S ∈ τ.clears → S ∈ R) T ?_
    clear T
    intro T ihT d h
    by_cases zero : active T = ∅
    · apply ih (by omega) T _ h
      exact orderLT_coords c T d fun w wl => by
        by_contra ne
        exact (Set.eq_empty_iff_forall_notMem.mp zero) w ⟨wl,ne⟩
    obtain ⟨w,len,ne⟩ := Set.nonempty_iff_ne_empty.mpr zero
    obtain ⟨b,z⟩ := scalar_hit c τ det h d len
    obtain ⟨s,t⟩ := wordOp w (by omega)
    suffices mem : T - b • c.wordOp w ∈ R from
      (R.sub_mem_iff_left (R.smul_mem _ t)).mp mem
    refine ihT _ ?_ ((orderLT _).sub_mem d ((orderLT _).smul_mem _ (by simpa [len] using c.wordOp_orderLT w)))
      (τ.clears.sub_mem h (τ.clears.smul_mem _ s))
    apply Set.ncard_lt_ncard _ (finite T)
    refine ⟨?_, fun incl => (incl (show w ∈ active T from ⟨len,ne⟩)).2 z⟩
    rintro v ⟨l,nz⟩
    refine ⟨l, fun eq => nz ?_⟩
    by_cases perm : v.Perm w
    · rwa [iterComm_perm (perm.map _)]
    rw [map_sub,map_smul,eq,c.wordOp_off w v (by omega) perm, smul_zero, sub_zero]

end TestFamily

open Filter

section

variable {σ : Type*} (F : Filter σ) [F.NeBot]

private def avg : (σ → B) →ₗ[B] B where
  toFun x := mk fun j => filterAverage F ℂ (fun i => coeff j (x i))
  map_add' x y := by
    ext j
    simp only [coeff_mk, map_add, Pi.add_apply]
    rw [← map_add]
    rfl
  map_smul' b x := by
    ext j
    simp only [RingHom.id_apply, coeff_mk, Pi.smul_apply, smul_eq_mul, coeff_mul]
    simp_rw [← smul_eq_mul (α := ℂ), ← map_smul]
    rw [← map_sum]
    congr 1; ext; simp

private lemma avg_zero (x : σ → B) (h : ∀ᶠ i in F, x i = 0) :
    avg F x = 0 :=
  (forall_coeff_eq_zero _).mp fun j => by
    show coeff j (mk (fun k => filterAverage F ℂ (fun i => coeff k (x i)))) = _
    rw [coeff_mk]
    apply filterAverage_eq; exact h.mono fun i e => by rw [e,map_zero]

private def avgOp (T : σ → Operator K n) : Operator K n where
  toFun v j := avg F (fun i => T i v j)
  map_add' v w := by
    funext j; rw [Pi.add_apply,← map_add]; congr 1; funext; simp
  map_smul' q v := by
    funext j; rw [RingHom.id_apply,Pi.smul_apply,← map_rat_smul]; congr 1; funext; simp

private lemma avgConst (T : σ → Operator K n) (e y)
    (h : ∀ᶠ i in F, constant (T i e) = y) :
    constant (avgOp F T e) = y := by
  funext j
  show constantCoeff (mk (fun k => filterAverage F ℂ (fun i => coeff k (T i e j)))) = _
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  apply filterAverage_eq
  filter_upwards [h] with i hi
  rw [coeff_zero_eq_constantCoeff_apply]
  exact congrFun hi j

private lemma avgTest [Fintype n] {m} {τ : TestFamily K n m} (p : τ.Test) (T : σ → Operator K n)
    (h : ∀ᶠ i in F, p.holds (T i)) : p.holds (avgOp F T) := by
  cases p with
  | eye v r =>
    simp only [TestFamily.Test.holds,dotProduct] at *
    change ∑ j, r j • avg F (fun i => T i v j) = 0
    simp_rw [← map_smul]
    rw [← map_sum]
    apply avg_zero
    filter_upwards [h] with i hi
    simpa using hi
  | cube v a =>
    simp only [TestFamily.Test.holds] at *
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    change ∑ u, cubeRow a u • avg F (fun i => T i (cubeInput v a u) j) = 0
    simp_rw [← map_smul]
    rw [← map_sum]
    apply avg_zero
    filter_upwards [h] with i hi
    simpa using congrFun hi j

end

def residue (e : n → A) :
    Operator K n →ₛₗ[constantCoeff (R := ℂ)] (n → ℂ) where
  toFun T := constant (T e)
  map_add' _ _ := by funext; simp [constant]
  map_smul' _ _ := by funext; simp [constant]

variable [Fintype n] {m : ℕ} {τ : TestFamily K n m}

def solutions (F : Finset τ.Test) : Submodule B (Operator K n) where
  carrier := { T | ∀ p ∈ F, p.holds T }
  zero_mem' p _ := by cases p <;> simp [TestFamily.Test.holds]
  add_mem' h g p e := by
    specialize h p e; specialize g p e
    cases p <;> simp only [TestFamily.Test.holds, LinearMap.add_apply] at *
    · rw [dotProduct_add,h,g,zero_add]
    · simp_rw [smul_add]; rw [Finset.sum_add_distrib,h,g,zero_add]
  smul_mem' b _ h p e := by
    specialize h p e
    cases p <;> simp only [TestFamily.Test.holds, LinearMap.smul_apply] at *
    · rw [dotProduct_smul,h,smul_zero]
    · simp_rw [smul_comm _ b]; rw [← Finset.smul_sum,h,smul_zero]

theorem TestFamily.finite_force (τ : TestFamily K n m) (det : τ.Detects)
    [Finite ι] (c : Coords K n ι)
    (pass : ∀ w, w.length ≤ m → ∀ v r, (v,r) ∈ τ.eye → r ⬝ᵥ (lift ∘ c.word w v) = 0)
    (e : n → A) (J : Submodule ℂ (n → ℂ))
    (aim : ∀ w, w.length ≤ m → constant (lift ∘ c.word w e) ∈ J) :
    ∃ F : Finset τ.Test, ∀ T, (∀ p ∈ F, p.holds T) → constant (T e) ∈ J := by
  classical
  have : RingHomSurjective (constantCoeff (R := ℂ)) := ⟨fun x => ⟨C x,constantCoeff_C x⟩⟩
  let P (F : Finset τ.Test) := (solutions F).map (residue e)
  obtain ⟨F,-,minimal⟩ := (measure (fun F => Module.finrank ℂ (P F))).wf.has_min Set.univ
    (Set.univ_nonempty)
  use F
  intro T hT
  have y : constant (T e) ∈ P F := Submodule.mem_map.mpr ⟨T,hT,rfl⟩
  have chooseSol (G : Finset τ.Test) : constant (T e) ∈ P G := by
    have anti : Antitone P := fun _ _ le => Submodule.map_mono (fun _ x p h => x p (le h))
    apply anti (Finset.subset_union_right (s₁ := F))
    rwa [Submodule.eq_of_le_of_finrank_le (anti Finset.subset_union_left)
      (le_of_not_gt (minimal _ (Set.mem_univ _)))]
  choose W hW res using fun G => Submodule.mem_map.mp (chooseSol G)
  have acc (p : τ.Test) : p.holds (avgOp atTop W) :=
    avgTest _ _ _ ((eventually_finset_mem_atTop p).mono fun G h => hW G p h)
  rw [← avgConst atTop W e _ (Eventually.of_forall res)]
  refine forced c τ det (J.comap (residue e)) ?_ (m+1) le_rfl (avgOp atTop W)
    (TestFamily.orderLT_of_all τ _ acc) (fun v r h => acc (.eye v r h))
  intro w wl
  constructor
  · intro v r h; rw [c.wordOp_apply]; exact pass _ (by simpa) v r h
  · show constant (c.wordOp w e) ∈ J
    rw [c.wordOp_apply]
    exact aim _ (by simpa)

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
