import OAI.RepresentationTheory.MixedTensor.Permutations

/-!
Pairwise contractions detect nonconstant invariants. The resulting rigidity makes each compatible
tensor automorphism scalar on intertwiners.
-/

namespace OAI.RepresentationTheory.MixedTensor.Contractions.Detector

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Algebraic
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

open Finset
variable {x : Word .lifted}

def Fixed (v : x.cols → ℂ) : Prop :=
  ∀ g i, ∑ j, act x g i j * v j = v i

def AnnihilatedByCaps (v : x.cols → ℂ) : Prop :=
  ∀ a b : Fin x.n, x.sign a = true → x.sign b = false →
  ∀ i j : x.cols, i a = 1 → i b = 1 → j a = 0 → j b = 0 →
    (∀ c, c ≠ a → c ≠ b → j c = i c) → v i = - v j

private def diagonalScaling : GL₂ where
  val := !![1, 0;0, 2]
  inv := !![1, 0;0, 2⁻¹]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

private def factor (b : Bool) : ℂ := if b then 2 else 2⁻¹

private theorem D_letter (b : Bool) (i j : BasisIndex) :
    letter b diagonalScaling i j =
      if i = j then (if i = 1 then factor b else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> cases b <;> rfl

private theorem D_diag (i : x.cols) (b : Bool)
    (hb : ∀ a, i a = 1 → x.sign a = b) :
    act x diagonalScaling i i = factor b ^ #{a | i a = 1} := by
  rw [act_eq_kron, kron_apply, ← prod_const, prod_filter]
  apply prod_congr rfl
  intro a _
  rw [D_letter, ite_eq_left rfl]
  split
  · rw [hb a (by assumption)]
  · rfl

private theorem D_off (i j : x.cols) (h : i ≠ j) :
    act x diagonalScaling i j = 0 := by
  rw [act_eq_kron, kron_apply]
  obtain ⟨a, h⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ a) (by rw [D_letter, ite_eq_right h])

private theorem factor_pow_ne (b : Bool) (n : ℕ) (h : n ≠ 0) :
    factor b ^ n ≠ 1 := by
  have h2 : (2 : ℂ)^n ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) h).ne'
  cases b
  · change ((2 : ℂ)⁻¹)^n ≠ 1
    rwa [inv_pow, Ne, inv_eq_one]
  · exact h2

variable {v : x.cols → ℂ}

private theorem both (f : Fixed v) (i : x.cols) (hv : v i ≠ 0)
    (hi : i ≠ 0) (b : Bool) : ∃ a, x.sign a = b ∧ i a = 1 := by
  by_contra! hn
  have un : ∀ a, i a = 1 → x.sign a = !b := by
    intro a ha
    have : x.sign a ≠ b := fun e => hn a e ha
    cases b <;> simpa using this
  have e := f diagonalScaling i
  rw [sum_eq_single_of_mem i (mem_univ i)
    (fun j _ h => by rw [D_off i j h.symm, zero_mul]), D_diag i _ un] at e
  obtain ⟨a, h⟩ := Function.ne_iff.mp hi
  have hi1 : i a = 1 := by
    change i a ≠ 0 at h
    generalize i a = z at *
    fin_cases z
    · exact (h rfl).elim
    · rfl
  exact factor_pow_ne _ _ (card_pos.mpr
    ⟨a, mem_filter.mpr ⟨mem_univ _, hi1⟩⟩).ne'
      (mul_right_cancel₀ hv (e.trans (one_mul _).symm))

private def upperUnipotent : GL₂ where
  val := !![1, 1;0, 1]
  inv := !![1, -1;0, 1]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num

private def extremalColumn (x : Word .lifted) : x.cols := fun a => if x.sign a then 0 else 1

private theorem extremalColumn_ne_zero (h : 0 < x.n) : extremalColumn x ≠ 0 := by
  intro e
  have all (a) : x.sign a = true := by
    have : extremalColumn x a = 0 := congrFun e a
    by_contra hn
    rw [extremalColumn, ite_eq_right hn] at this
    exact absurd this (by decide)
  have w := x.balanced rfl
  simp [Signs.weight, chargeSign, all] at w
  omega

private theorem extremalColumn_val (h : 0 < x.n) (f : Fixed v) : v (extremalColumn x) = 0 := by
  by_contra hn
  obtain ⟨a, ha, ha'⟩ := both f _ hn (extremalColumn_ne_zero h) true
  rw [extremalColumn, ite_eq_left ha] at ha'
  exact absurd ha' (by decide)

private def k (b : Bool) (j : BasisIndex) : ℂ :=
  if b then 1 else if j = 0 then -1 else 1

private theorem U_letter (b : Bool) (j : BasisIndex) :
    letter b upperUnipotent (if b then 0 else 1) j = k b j := by
  fin_cases j <;> cases b <;> rfl

private theorem extremalColumn_ne (i : x.cols) : act x upperUnipotent (extremalColumn x) i ≠ 0 := by
  simp only [act_eq_kron, kron_apply, extremalColumn, U_letter]
  exact prod_ne_zero_iff.mpr (fun _ _ => by unfold k; split_ifs <;> simp)

private theorem extremalColumn_neg (a b : Fin x.n) (ha : x.sign a = true) (hb : x.sign b = false)
    (i j : x.cols) (hi : i b = 1) (hj : j b = 0)
    (e : ∀ c, c ≠ a → c ≠ b → j c = i c) :
    act x upperUnipotent (extremalColumn x) i = -act x upperUnipotent (extremalColumn x) j := by
  simp only [act_eq_kron, kron_apply, extremalColumn, U_letter]
  rw [← prod_erase_mul univ _ (mem_univ b)]
  conv => rhs; rw [← prod_erase_mul univ _ (mem_univ b), ← mul_neg]
  congr 1
  · apply prod_congr rfl
    intro c hc
    by_cases h : c = a
    · simp [h, ha, k]
    · rw [e c h (mem_erase.mp hc).1]
  rw [hi, hj, hb]
  simp [k]

private def height (i : x.cols) : ℕ := #{c | i c = 1}

private theorem ht_lt (a b : Fin x.n)
    (i j : x.cols) (hi : i b = 1) (ha : j a = 0) (hb : j b = 0)
    (e : ∀ c, c ≠ a → c ≠ b → j c = i c) :
    height j < height i := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · simp only [subset_iff, mem_filter, mem_univ, true_and]
    intro c hc
    have ca : c ≠ a := by rintro rfl; simp [ha] at hc
    have cb : c ≠ b := by rintro rfl; simp [hb] at hc
    rwa [← e c ca cb]
  · simp only [subset_iff, mem_filter, mem_univ, true_and]
    intro h
    have := h hi
    simp [hb] at this

private theorem same_val (f : Fixed v) (d : AnnihilatedByCaps v) (i : x.cols) (hi : v i ≠ 0) :
    act x upperUnipotent (extremalColumn x) i * v i = act x upperUnipotent (extremalColumn x) 0 *
      v 0 := by
  induction i using (measure height).wf.induction with
  | h i ih =>
    by_cases z : i = 0
    · rw [z]
    obtain ⟨a, ha, ia⟩ := both f i hi z true
    obtain ⟨b, hb, ib⟩ := both f i hi z false
    let j : x.cols := fun c => if c = a ∨ c = b then 0 else i c
    have ja : j a = 0 := by simp [j]
    have jb : j b = 0 := by simp [j]
    have e (c : Fin x.n) (ca : c ≠ a) (cb : c ≠ b) : j c = i c := by
      simp [j, ca, cb]
    have vd := d a b ha hb i j ia ib ja jb e
    have hj : v j ≠ 0 := by rw [← neg_ne_zero, ← vd]; exact hi
    rw [extremalColumn_neg a b ha hb i j ib jb e, vd, neg_mul_neg]
    exact ih j (ht_lt a b i j ib ja jb e) hj

theorem zero (h : 0 < x.n) (f : Fixed v) (d : AnnihilatedByCaps v) (i : x.cols) :
    v i = 0 := by
  classical
  by_contra hn
  let t := fun j => act x upperUnipotent (extremalColumn x) j * v j
  have he : ∑ j, t j = 0 := (f upperUnipotent (extremalColumn x)).trans (extremalColumn_val h f)
  have eq : ∑ j, t j = #{j | v j ≠ 0} • t i := by
    rw [← sum_const, sum_filter]
    apply sum_congr rfl
    intro j _
    split
    · rename_i hj
      exact (same_val f d j hj).trans (same_val f d i hn).symm
    · rename_i hj
      simp [t, not_not.mp hj]
  rw [eq, nsmul_eq_mul] at he
  exact mul_ne_zero
    (Nat.cast_ne_zero.mpr (card_pos.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ i, hn⟩⟩).ne')
    (mul_ne_zero (extremalColumn_ne _) hn) he

end

end OAI.RepresentationTheory.MixedTensor.Contractions.Detector

/-! Contraction of an invariant at its first +- slots. -/

namespace OAI.RepresentationTheory.MixedTensor.Contractions

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Algebraic
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

abbrev cap : RepHom oppositePair .nil :=
  Matrix.of fun _ i =>
    (if i = constantColumn 0 then 1 else 0) + (if i = constantColumn 1 then 1 else 0)

private theorem constantColumn_ne : constantColumn 0 ≠ constantColumn 1 := by
  exact fun e => (by decide : (0 : OAI.Geometry.ExoticSphere.AnnularWords.BasisIndex) ≠ 1) (congrFun e (0 : Fin 2))

theorem cap_ne : cap ≠ 0 := by
  intro e
  have := congrArg (fun m => m 0 (constantColumn 0)) e
  simp [cap, constantColumn_ne] at this

theorem cap_apply (a : (Word.nil (h := .lifted)).cols) (i : oppositePair.cols) :
    cap a i = if i (0 : Fin 2) = i (1 : Fin 2) then 1 else 0 := by
  by_cases h0 : i = constantColumn 0
  · subst i; simp [cap, constantColumn_ne]
  by_cases h1 : i = constantColumn 1
  · subst i; simp [cap, constantColumn_ne.symm]
  rw [ite_eq_right]
  · simp [cap, h0, h1]
  intro e
  have eq : i = constantColumn (i (0 : Fin 2)) := by
    funext z
    change Fin 2 at z
    fin_cases z
    · rfl
    · exact e.symm
  generalize i (0 : Fin 2) = k at eq
  fin_cases k
  · exact h0 eq
  · exact h1 eq

private theorem cap_apply_sum (a : (Word.nil (h := .lifted)).cols)
    (v : oppositePair.cols → ℂ) :
    ∑ i, cap a i * v i = v (constantColumn 0) + v (constantColumn 1) := by
  simp [cap, add_mul, Finset.sum_add_distrib]

private theorem act_constantColumn (g : GL₂) (k : BasisIndex) (j : oppositePair.cols) :
    act oppositePair g (constantColumn k) j =
      g.inv (j (1 : Fin 2)) k * g.val k (j (0 : Fin 2)) := by
  rw [act_eq_kron, kron_apply]
  exact (Fin.prod_univ_two (fun a => letter (oppositePair.sign a) g k (j a))).trans
    (mul_comm ..)

theorem intertwines_cap : Intertwines oppositePair .nil cap := by
  intro g
  rw [act_blank, Matrix.one_mul]
  ext a i
  have := congrArg (fun m => m (i (1 : Fin 2)) (i (0 : Fin 2))) g.inv_val
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this
  rw [Matrix.mul_apply, cap_apply_sum a (fun k => act oppositePair g k i), act_constantColumn,
      act_constantColumn,
    this, cap_apply]
  simp only [eq_comm]

variable {x y : Word .lifted}

private theorem wide_sum (a : (Word.nil (h := .lifted)).cols)
    (v : (oppositePair.append y).cols → ℂ) (j : y.cols) :
    ∑ i, wordReindexedKron cap (1 : RepHom y y) (Fin.append a j) i * v i =
      v (Fin.append (constantColumn 0) j) + v (Fin.append (constantColumn 1) j) := by
  rw [← (appendEquiv oppositePair y).sum_comp, Fintype.sum_prod_type]
  simpa [appendEquiv_apply, wordReindexedKron_apply, Matrix.one_apply]
    using cap_apply_sum a (fun k => v (Fin.append k j))

theorem caps_separate (h : 0 < x.n) (u : RepHom .nil x)
    (hu : Intertwines .nil x u)
    (vanish : ∀ (y : Word .lifted) (r : SignedPermutation x (oppositePair.append y)),
      wordReindexedKron cap (1 : RepHom y y) * (r.perm * u) = 0) :
    u = 0 := by
  ext i o
  apply Detector.zero h (v := fun i => u i o)
  · intro g i
    have he := hu g
    rw [act_blank, Matrix.mul_one] at he
    exact congrArg (fun m => m i o) he.symm
  · intro a b ha hb i j ia ib ja jb e
    obtain ⟨y, r, ra, rb⟩ := oppositePair_cut x a b ha hb
    obtain ⟨k, ei, ej⟩ := r.oppositePair_cols ra rb i j ia ib ja jb e
    rw [ei, ej]
    have E := congrArg (fun m => m (Fin.append o k) o) (vanish y r)
    simp only [Matrix.zero_apply] at E
    rw [Matrix.mul_apply, wide_sum o (fun i => (r.perm * u) i o) k,
      r.perm_mul, r.perm_mul] at E
    exact eq_neg_of_add_eq_zero_right E

theorem eval_line (u : RepHom oppositePair .nil)
    (hu : Intertwines oppositePair .nil u) :
    ∃ c : ℂ, u = c • cap := by
  let v : intertwiner oppositePair .nil := ⟨cap, (mem_intertwiner ..).mpr intertwines_cap⟩
  have vn : v ≠ 0 := fun e => cap_ne (congrArg Subtype.val e)
  have d : Module.finrank ℂ (intertwiner oppositePair .nil) = 1 :=
    finrank_intertwiner_eq oppositePair .nil
      (by rw [oppositePair.balanced rfl, Word.weight_nil]) 1 rfl
  obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' v vn).mp d
    ⟨u, (mem_intertwiner ..).mpr hu⟩
  exact ⟨c, congrArg Subtype.val e.symm⟩

end

end OAI.RepresentationTheory.MixedTensor.Contractions

namespace OAI.RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Algebraic
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

variable {x y s t : Word .lifted}

private theorem box_smul (c : ℂ) (u : RepHom x y) (v : RepHom s t) :
    wordReindexedKron (c • u) v = c • wordReindexedKron u v := by
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := (appendEquiv y t).surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := (appendEquiv x s).surjective j
  rw [appendEquiv_apply, appendEquiv_apply, wordReindexedKron_apply, Matrix.smul_apply,
      Matrix.smul_apply,
    wordReindexedKron_apply, smul_mul_assoc]

variable (r : TensorAutomorphism)

def capScalar : ℂ := (eval_line _ (r.intertwines_transform _ intertwines_cap)).choose

theorem transform_cap : r.transform _ intertwines_cap = r.capScalar • cap :=
  (eval_line _ (r.intertwines_transform _ intertwines_cap)).choose_spec

def lengthFactor (x : Word .lifted) : ℂ := r.capScalar ^ (x.n/2)

theorem lengthFactor_blank : r.lengthFactor .nil = 1 := pow_zero _

theorem lengthFactor_cat (x y : Word .lifted) :
    r.lengthFactor (x.append y) = r.lengthFactor x * r.lengthFactor y := by
  have e := x.parity
  rw [x.balanced rfl] at e
  rw [lengthFactor, Word.n_append, show (x.n + y.n)/2 = x.n/2 + y.n/2 by omega, pow_add]
  rfl

theorem lengthFactor_oppositePair : r.lengthFactor oppositePair = r.capScalar := pow_one _

private theorem blank_step (u : RepHom .nil (Word.nil (h := .lifted)))
    (hu : Intertwines .nil .nil u) : r.transform u hu = u := by
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, u = t • (1 : RepHom .nil (Word.nil (h := .lifted))) := by
    refine ⟨u 0 0, ?_⟩
    have : IsEmpty (Fin (Word.nil (h := .lifted)).n) := Fin.isEmpty'
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [r.smul _ (intertwines_one _), r.one]

private theorem transform_invariant (x : Word .lifted) (u : RepHom .nil x)
    (hu : Intertwines .nil x u) : r.lengthFactor x • r.transform u hu = u := by
  induction x using (measure (fun x : Word .lifted => x.n)).wf.induction with
  | h x ih =>
    by_cases zero : x.n = 0
    · obtain rfl := (Word.n_eq_zero_iff x).mp zero
      rw [r.lengthFactor_blank, one_smul, r.blank_step]
    apply sub_eq_zero.mp
    apply caps_separate (Nat.pos_of_ne_zero zero)
    · intro g
      rw [Matrix.sub_mul, Matrix.mul_sub,
        intertwines_smul _ (r.intertwines_transform u hu) g, hu]
    intro y p
    have lt : (Word.nil.append y).n < x.n := by
      rw [p.length]
      change 0 + y.n < 2 + y.n
      omega
    have tc : r.lengthFactor (Word.nil.append y) * r.capScalar = r.lengthFactor x := by
      rw [mul_comm, lengthFactor_cat, lengthFactor_blank, one_mul, ← lengthFactor_oppositePair,
          ← lengthFactor_cat]
      unfold lengthFactor
      rw [p.length]

    have cv := intertwines_box intertwines_cap (intertwines_one y)
    have cu := intertwines_mul p.intertwines_perm hu
    have e := ih _ lt _ (intertwines_mul cv cu)
    rw [r.mul _ _ cv cu, r.box _ _ intertwines_cap (intertwines_one y),
      r.transform_cap, r.one, box_smul, r.mul _ _ p.intertwines_perm hu, r.perm,
      Matrix.smul_mul, smul_smul, tc] at e
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, e, sub_self]

private def coev (x : Word .lifted) : RepHom .nil (x.append (dual x)) :=
  Matrix.of fun i _ =>
    let a := (appendEquiv x (dual x)).symm i
    if a.1 = a.2 then 1 else 0

private theorem coev_app (i j : x.cols) (o) :
    coev x (Fin.append i j) o = if i = j then 1 else 0 := by
  rw [← appendEquiv_apply x (dual x)]
  simp only [coev, Matrix.of_apply, Equiv.symm_apply_apply]

private theorem coev_box (u : RepHom x y) (v : RepHom (dual x) s)
    (i : y.cols) (j : s.cols) (o) :
    (wordReindexedKron u v * coev x) (Fin.append i j) o =
      (u * (show RepHom s x from Matrix.transpose v)) i j := by
  rw [Matrix.mul_apply, ← (appendEquiv x (dual x)).sum_comp, Fintype.sum_prod_type]
  simp only [appendEquiv_apply, wordReindexedKron_apply, coev_app, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

private theorem intertwines_coev (x : Word .lifted) :
    Intertwines .nil _ (coev x) := by
  intro g
  rw [act_blank, Matrix.mul_one, act_cat, ← wordReindexedKron]
  ext i o
  obtain ⟨⟨i, j⟩, rfl⟩ := (appendEquiv x (dual x)).surjective i
  rw [appendEquiv_apply, coev_app, coev_box, act_dual, Matrix.transpose_transpose,
    ← act_mul, mul_inv_cancel, act_one, Matrix.one_apply]

theorem rescale_action (u : RepHom x y) (hu : Intertwines x y u) :
    r.lengthFactor y • r.transform u hu = r.lengthFactor x • u := by
  have cy := intertwines_box hu (intertwines_one (dual x))
  have e := congrArg (fun m => r.lengthFactor x • m) (r.transform_invariant _ _
    (intertwines_mul cy (intertwines_coev x)))
  rw [r.mul _ _ cy (intertwines_coev x),
    r.box _ _ hu (intertwines_one (dual x)), r.one,
    lengthFactor_cat, mul_comm (r.lengthFactor y), smul_smul,
    ← mul_assoc, ← lengthFactor_cat, mul_comm _ (r.lengthFactor y),
    ← smul_smul, ← Matrix.mul_smul, r.transform_invariant] at e
  ext i j
  have := congrArg (fun m => m (Fin.append i j) 0) e
  simpa only [Matrix.smul_apply, coev_box, Matrix.transpose_one, Matrix.mul_one]
    using this

theorem lengthFactor_dual (x : Word .lifted) : r.lengthFactor (dual x) = r.lengthFactor x := rfl

theorem c_mul_self (hr : r.Involutive) : r.capScalar * r.capScalar = 1 := by
  have e := r.rescale_action _ (r.intertwines_transform_dual _ intertwines_cap)
  rw [hr, lengthFactor_dual, lengthFactor_blank, lengthFactor_dual, lengthFactor_oppositePair,
      transform_cap, smul_smul] at e
  exact (smul_left_injective ℂ cap_ne) e.symm

theorem lengthFactor_mul_self (hr : r.Involutive) (x : Word .lifted) :
    r.lengthFactor x * r.lengthFactor x = 1 := by
  rw [lengthFactor, ← mul_pow, r.c_mul_self hr, one_pow]

end

end OAI.RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism

namespace OAI.RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Algebraic
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.ExoticSphere.AnnularWords

open Algebraic.GL2

private def symplecticMatrix : GL₂ where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; simp

private theorem contragredient_J : contragredient symplecticMatrix = symplecticMatrix := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem J_mul_self : symplecticMatrix * symplecticMatrix = center (-1) := by
  apply Units.ext
  rw [Units.val_mul, center_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem J_pres (g : GL₂) :
    symplecticMatrix.val * (g.val.adjugate).transpose = g.val * symplecticMatrix.val := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem J_exchange (g : GL₂) :
    ∃ z, symplecticMatrix * contragredient g = center z * (g * symplecticMatrix) := by
  refine ⟨Units.mk0 _ (inv_ne_zero (det_ne g)), Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, Units.val_mul, center_val,
    smul_mul_assoc, one_mul]
  change symplecticMatrix.val * g.inv.transpose = (det g)⁻¹ • _
  rw [GL2.inv_eq, Matrix.transpose_smul, Matrix.mul_smul, J_pres]

private theorem center_triv (x : Word .lifted) (z : ℂˣ) :
    act x (center z) = 1 := by
  rw [act_center, x.balanced rfl, zpow_zero, one_smul]

private theorem J_sq (x : Word .lifted) : act x symplecticMatrix * act x symplecticMatrix = 1 := by
  rw [← act_mul, J_mul_self, center_triv]

variable (r : TensorAutomorphism)

/-- Comparison matrix **from** dual x **to** x. -/
def intertwiner (x : Word .lifted) : RepHom x x := r.lengthFactor x • act x symplecticMatrix

theorem intertwiner_equivariant (x : Word .lifted) :
    Intertwines (dual x) x (r.intertwiner x) := by
  apply intertwines_smul
  intro g
  obtain ⟨z, e⟩ := J_exchange g
  rw [← act_contragredient, ← act_mul, ← act_mul, e, act_mul,
    center_triv, one_mul]

theorem natural {x y : Word .lifted} (u : RepHom x y) (hu : Intertwines x y u) :
    r.intertwiner y * r.transform u hu = u * r.intertwiner x := by
  rw [TensorAutomorphism.intertwiner, TensorAutomorphism.intertwiner, Matrix.smul_mul,
      ← Matrix.mul_smul, r.rescale_action,
    Matrix.mul_smul, Matrix.mul_smul, hu symplecticMatrix]

theorem intertwiner_dual (x : Word .lifted) : r.intertwiner (dual x) = r.intertwiner x := by
  rw [TensorAutomorphism.intertwiner, TensorAutomorphism.intertwiner, lengthFactor_dual,
      ← act_contragredient, contragredient_J]

theorem intertwiner_sq (hr : r.Involutive) (x : Word .lifted) :
    r.intertwiner x * r.intertwiner x = 1 := by
  rw [TensorAutomorphism.intertwiner, smul_mul_assoc, Matrix.mul_smul, J_sq, smul_smul,
    r.lengthFactor_mul_self hr, one_smul]

end

end OAI.RepresentationTheory.MixedTensor.Contractions.TensorAutomorphism
