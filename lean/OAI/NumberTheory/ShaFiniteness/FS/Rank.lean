module

public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.FS.RankOp
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Spectator rank formula on invariant cuts

If an action satisfies the spectator-matrix rank formula, this remains true
on invariant cuts. For binary diagonal masks this follows by equidecomposition,
and then in general by selecting minors. Used in passing to bins in reconstruction
(`ops`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA

namespace Op
section Matrix
open Matrix Classical
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]


private theorem mask_cols (A : Matrix I I K) :
    ∃ f : I → Prop, let M : Matrix I I K := diagonal (fun i => if f i then 1 else 0)
    M.rank = A.rank ∧ (A * M).rank = A.rank := by
  obtain ⟨κ, c, hci, hcsp, hcli⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective c hci
  refine ⟨(· ∈ Set.range c), ?_, ?_⟩
  · rw [A.rank_eq_finrank_span_cols, ← hcsp, finrank_span_eq_card hcli, rank_diagonal]
    simp
    exact Fintype.card_congr (Equiv.ofInjective c hci).symm
  · apply le_antisymm (rank_mul_le_left ..)
    rw [A.rank_eq_finrank_span_cols, ← hcsp, rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨c i, ?_⟩
    funext j
    simp [Matrix.col]
    rfl

private theorem mask_rows (A : Matrix I I K) :
    ∃ f : I → Prop, let M : Matrix I I K := diagonal (fun i => if f i then 1 else 0)
    M.rank = A.rank ∧ (M * A).rank = A.rank := by
  obtain ⟨f, hm, hr⟩ := mask_cols Aᵀ
  rw [rank_transpose] at hm hr
  refine ⟨f, hm, ?_⟩
  rw [← rank_transpose, transpose_mul, diagonal_transpose, hr]

end Matrix


variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

theorem exists_mul_mask (A : Op S K G) :
    ∃ f : IPred S, (mask f : Op S K G).rank = A.rank ∧ (A * mask f).rank = A.rank := by
  suffices ∃ f : IPred S,
      (mask f : Op S K G).rawRank = A.rawRank ∧ (A * mask f).rawRank = A.rawRank by
    obtain ⟨f,h₁,h₂⟩ := this
    exact ⟨f, by unfold rank; rw [h₁], by unfold rank; rw [h₂]⟩
  standardize
  classical
  obtain ⟨f,h₁,h₂⟩ := mask_cols (A.map (fun a => a.coeff 1))
  refine ⟨f, ?_, ?_⟩
  · rw [← h₁]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · refine Eq.trans ?_ h₂
    congr 1
    ext i j
    simp
    split_ifs <;> simp

theorem exists_mask_mul (A : Op S K G) :
    ∃ f : IPred S, (mask f : Op S K G).rank = A.rank ∧ (mask f * A).rank = A.rank := by
  suffices ∃ f : IPred S,
      (mask f : Op S K G).rawRank = A.rawRank ∧ (mask f * A).rawRank = A.rawRank by
    obtain ⟨f,h₁,h₂⟩ := this
    exact ⟨f, by unfold rank; rw [h₁], by unfold rank; rw [h₂]⟩
  standardize
  classical
  obtain ⟨f,h₁,h₂⟩ := mask_rows (A.map (fun a => a.coeff 1))
  refine ⟨f, ?_, ?_⟩
  · rw [← h₁]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> simp [MonoidAlgebra.one_def]
  · refine Eq.trans ?_ h₂
    congr 1
    ext i j
    simp
    split_ifs <;> simp



private theorem disj_perm {I : Type} [Finite I] (f : I → Prop)
    (h : Nonempty ({i // f i} ↪ {i // ¬ f i})) :
    ∃ e : Equiv.Perm I, ∀ i, f i → ¬ f (e i) := by
  obtain ⟨u⟩ := h
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ u)
    Subtype.val_injective (Subtype.val_injective.comp u.injective)
  exact ⟨e, fun i hi ↦ show ¬ f (e (Subtype.val ⟨i,hi⟩)) by
    rw [he]
    exact (u ⟨i,hi⟩).2⟩

private theorem disj_perm' {I : Type} [Fintype I] (f : I → Prop) :
    ∃ (f' : I → Prop) (e : Equiv.Perm I),
      (f' = f ∨ f' = (¬ f ·)) ∧ ∀ i, f' i → ¬ f' (e i) := by
  classical
  rcases le_total (Fintype.card {i // f i}) (Fintype.card {i // ¬ f i}) with h|h
  · obtain ⟨e,he⟩ := disj_perm f (Function.Embedding.nonempty_of_card_le h)
    exact ⟨_, e, .inl rfl, he⟩
  · obtain ⟨e,he⟩ := disj_perm (¬ f ·)
      (Function.Embedding.nonempty_of_card_le (by simpa using h))
    exact ⟨_, e, .inr rfl, he⟩


theorem mask_double (f : IPred S) :
    ∃ f' g r, (f' = f ∨ f' = (★(fun i => ¬ f i) : IPred S)) ∧
      mask r = mask f' + (mask g : Op S K G) ∧
      mask f' * (mask g : Op S K G) = 0 ∧
      ∃ P Q : Op S K G, P.Pure ∧ P.Binary ∧ Q.Pure ∧ Q.Binary ∧
        mask g = P * mask f' * Q ∧ mask f' = Q * mask g * P := by
  standardize
  classical
  obtain ⟨f', e, h0, h⟩ := disj_perm' f
  let P : Matrix _ _ (MonoidAlgebra K G) := .of fun i j => if e i = j then 1 else 0
  let Q : Matrix _ _ (MonoidAlgebra K G) := .of fun i j => if e.symm i = j then 1 else 0
  refine ⟨f', f' ∘ e, fun i => f' i ∨ f' (e i), h0, ?_, ?_, P, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.diagonal_add]
    congr 1; funext i
    by_cases hi : f' i <;> simp [hi, h i]
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i
    by_cases hi : f' i <;> simp [hi, h i]
  · intro i j g
    by_cases hg : g = 1
    · simp [hg]
    simp [P]
    split_ifs <;> simp [MonoidAlgebra.one_def, Ne.symm hg]
  · intro i j g
    simp [P]
    split_ifs <;> simp [MonoidAlgebra.one_def, Finsupp.single_apply]
    exact (Classical.em _).symm

  · intro i j g
    by_cases hg : g = 1
    · simp [hg]
    simp [Q]
    split_ifs <;> simp [MonoidAlgebra.one_def, Ne.symm hg]
  · intro i j g
    simp [Q]
    split_ifs <;> simp [MonoidAlgebra.one_def, Finsupp.single_apply]
    exact (Classical.em _).symm
  · rw [mul_assoc]
    ext i j : 1
    rw [Matrix.mul_apply]
    simp only [P,Q,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [Matrix.diagonal_apply]
  · rw [mul_assoc]
    ext i j : 1
    rw [Matrix.mul_apply]
    simp only [P,Q,Matrix.of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [Matrix.diagonal_apply]


end Op

open Op OAI.NumberTheory.HeckeWeil.AR Stage Obj
variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {C : Stage} {V : C.Obj}

structure SpecAction (n : ℕˢ) (act : Op S K G → (V ⟶ₒ V)) : Prop where
  add {A B} : A.Rat n → B.Rat n → act (A+B) = act A + act B
  mul {A B} : A.Rat n → B.Rat n → act (A*B) = act A * act B
  one : act 1 = 1

/-- Spectator rank formula. -/
structure SpecRank (n : ℕˢ) (act : Op S K G → (V ⟶ₒ V)) : Prop extends SpecAction n act where
  range {A} : A.Rat n → A.Pure → len (act A).range = V.vol * A.rank

namespace SpecAction

def Stable (n : ℕˢ) (act : Op S K G → (V ⟶ₒ V)) (X : V.Cut) : Prop :=
  ∀ ⦃A⦄, A.Rat n → A.Pure → (act A).map X ≤ X

variable {n : ℕˢ} {act : Op S K G → (V ⟶ₒ V)} (h : SpecAction n act)


variable [NumberField K]
include h

theorem zero : act 0 = 0 := by
  have e := h.add rat_zero rat_zero
  simpa using e.symm

variable {X : V.Cut} (hx : Stable n act X)
include hx

private theorem len_mask_add (f g : IPred S) (hfg : mask f * (mask g : Op S K G) = 0) :
    len ((act (mask f + mask g)).map X) =
      len ((act (mask f)).map X) + len ((act (mask g)).map X) := by
  have hf : (mask f : Op S K G).Rat n := (good_mask f).rat
  have hg : (mask g : Op S K G).Rat n := (good_mask g).rat
  rw [h.add hf hg]
  apply Hom.len_add_map
  · rw [← h.mul hf hf, mask_idem]
  · rw [← h.mul hf hg, hfg, h.zero]
  · rw [← h.mul hg hf, (mask_commute g f).eq, hfg, h.zero]
  · exact hx hf (pure_mask f)

variable [Fits S n]

private theorem sandwich {A P Q : Op S K G}
    (ha : A.Rat n) (hp : P.Rat n) (hq : Q.Rat n) (hq' : Q.Pure) :
    len ((act (P*A*Q)).map X) ≤ len ((act A).map X) := by
  rw [h.mul (hp.mul ha) hq, h.mul hp ha, Hom.mul_map, Hom.mul_map]
  exact (Hom.len_map_le ..).trans (len_mono ((act A).map_mono (hx hq hq')))



variable [Nonempty S]

private theorem discrepancy_double (f : IPred S) :
    let d (A : Op S K G) := len ((act A).map X) - len X * A.rank
    ∃ r : IPred S, |d (mask r)| = |d (mask f)| * 2 := by
  intro d
  have hadd (f g : IPred S) (hfg : mask f * (mask g : Op S K G) = 0) :
      d (mask f + mask g) = d (mask f) + d (mask g) := by
    unfold d
    rw [h.len_mask_add hx f g hfg, mask_rank_add _ _ hfg]
    ring
  obtain ⟨f', g, r, he, hr, hfg, P,Q,hp',hpb,hq',hqb,hg,hf'⟩ := mask_double (K:=K) (G:=G) f
  have hp : P.Rat n := (hpb.good hp'.supp).rat
  have hq : Q.Rat n := (hqb.good hq'.supp).rat

  have hsame : d (mask g) = d (mask f') := by
    unfold d
    congr 1
    · apply le_antisymm
      · rw [hg]
        exact h.sandwich hx (good_mask _).rat hp hq hq'
      · rw [hf']
        exact h.sandwich hx (good_mask _).rat hq hp hp'
    congr 1
    apply le_antisymm
    · rw [hg]
      exact ((hp'.mul (pure_mask _)).rank_mul_le_left hq').trans
        (hp'.rank_mul_le_right (pure_mask _))
    · rw [hf']
      exact ((hq'.mul (pure_mask _)).rank_mul_le_left hp').trans
        (hq'.rank_mul_le_right (pure_mask _))
  have hcompl : |d (mask f')| = |d (mask f)| := by
    rcases he with rfl|he
    · rfl
    have hcompl : mask f * (mask f' : Op S K G) = 0 := by
      rw [he, mask_mul, ← mask_false]
      congr 1; standardize; simp
    have hone : (1 : Op S K G) = mask f + mask f' := by
      rw [← mask_true, he]
      standardize
      rw [Matrix.diagonal_add]
      congr 1; funext i; by_cases hi : f i <;> simp [hi]
    have hd : d (mask f') = - d (mask f) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← hadd f f' hcompl, ← hone]
      simp [d,h.one]
    rw [hd, abs_neg]
  use r
  rw [hr, hadd _ _ hfg, hsame, ← mul_two, abs_mul, hcompl,
    abs_of_pos (by norm_num : (0:ℝ)<2)]


theorem mask_formula (f : IPred S) :
    len ((act (mask f)).map X) = len X * (mask f : Op S K G).rank := by
  let d (f : IPred S) := |len ((act (mask f)).map X) - len X * (mask f : Op S K G).rank|
  have hbd : BddAbove (Set.range d) := by
    use len X
    rintro _ ⟨g,rfl⟩
    unfold d
    apply abs_sub_le_iff.mpr
    constructor
    · exact (sub_le_self _ (mul_nonneg X.len_nonneg (rank_nonneg _))).trans
        (Hom.len_map_le ..)
    · exact (sub_le_self _ (Cut.len_nonneg _)).trans
        (mul_le_of_le_one_right X.len_nonneg (rank_le_one _))
  let : Nonempty (IPred S).El := ⟨f⟩
  have hhalf : iSup d ≤ iSup d / 2 := by
    refine ciSup_le fun g => ?_
    obtain ⟨r, hr : d r = d g * 2⟩ := h.discrepancy_double hx g
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← hr]
    exact le_ciSup hbd r
  have hz : d f ≤ 0 := (le_ciSup hbd f).trans (by linarith only [hhalf])
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hz)

end SpecAction

namespace SpecRank

variable [NumberField K] [Nonempty S] {n : ℕˢ} [Fits S n] {act : Op S K G → (V ⟶ₒ V)}
  (h : SpecRank n act) {X : V.Cut} (hx : SpecAction.Stable n act X)
include h hx

/-- Rank formula inside any invariant cut. -/
theorem len_map {T : Op S K G} (ht : T.Rat n) (ht' : T.Pure) :
    len ((act T).map X) = len X * T.rank ∧
      len (X ⊓ (act T).range) = len X * T.rank := by
  have lower : len X * T.rank ≤ len ((act T).map X) := by
    obtain ⟨f,hf,hf'⟩ := exists_mul_mask T
    have hfm : (mask f : Op S K G).Rat n := (good_mask f).rat
    have inj : len ((act T).map (act (mask f)).range) = len (act (mask f)).range := by
      rw [← Hom.map_top, ← Hom.mul_map, ← h.mul ht hfm, Hom.map_top, Hom.map_top,
        h.range (ht.mul hfm) (ht'.mul (pure_mask _)), h.range hfm (pure_mask _), hf', hf]

    rw [← hf, ← h.mask_formula hx,
      ← Hom.len_map_eq_of_le inj ((act (mask f)).map_le_range X)]
    exact len_mono ((act T).map_mono (hx hfm (pure_mask _)))
  have upper : len (X ⊓ (act T).range) ≤ len X * T.rank := by
    obtain ⟨f,hf,hf'⟩ := exists_mask_mul T
    have hfm : (mask f : Op S K G).Rat n := (good_mask f).rat
    have inj : len ((act (mask f)).map (act T).range) = len (act T).range := by
      rw [← Hom.map_top, ← Hom.mul_map, ← h.mul hfm ht, Hom.map_top, Hom.map_top,
        h.range (hfm.mul ht) ((pure_mask _).mul ht'), h.range ht ht', hf']
    rw [← Hom.len_map_eq_of_le inj inf_le_right, ← hf, ← h.mask_formula hx]
    exact len_mono ((act _).map_mono inf_le_left)
  have mid : len ((act T).map X) ≤ len (X ⊓ (act T).range) :=
    len_mono (le_inf (hx ht ht') ((act T).map_le_range _))
  exact ⟨le_antisymm (mid.trans upper) lower, le_antisymm upper (lower.trans mid)⟩

theorem map_eq_inf [C.Strict] {T : Op S K G} (ht : T.Rat n) (ht' : T.Pure) :
    (act T).map X = X ⊓ (act T).range :=
  eq_of_len_eq (le_inf (hx ht ht') ((act T).map_le_range _))
    ((h.len_map hx ht ht').1.trans (h.len_map hx ht ht').2.symm)

end SpecRank
end OAI.NumberTheory.ShaFiniteness
