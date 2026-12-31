module

public import OAI.NumberTheory.Langlands.Tensor.Simulates

/-!
# Rectangular form of restrictions
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Finite X] [Field K] {τ : Tariff K}

section

variable {α β γ : X → Type}

/-- Relation on rectangles (one leg per site). -/
def LR (τ : Tariff K) (t : (∀ x, α x) → K) (u : (∀ x, β x) → K) : Prop :=
  ∃ M : ∀ x, Matrix (β x) (α x) K, (∀ x, τ.op (M x) ≤ 0) ∧ legMap M t = u

variable [∀ x, Finite (α x)] [∀ x, Finite (β x)] [∀ x, Finite (γ x)]
variable {t : (∀ x, α x) → K} {u : (∀ x, β x) → K} {v : (∀ x, γ x) → K}

theorem LR.trans (h : LR τ t u) (k : LR τ u v) : LR τ t v := by
  let := fun x => Fintype.ofFinite (β x)
  obtain ⟨M,hM,rfl⟩ := h
  obtain ⟨N,hN,rfl⟩ := k
  exact ⟨fun x => N x * M x, fun x => (τ.op_mul ..).trans
    (add_nonpos (hN x) (hM x)), legMap_mul ..⟩

theorem LR.refl (h : Test.mk (.legs id) t = Test.mk (.legs id) u) : LR τ t u := by
  classical
  let := Fintype.ofFinite X
  obtain ⟨R,r⟩ := Test.mk_eq_iff.mp h
  let S (x) (i : β x) (j : α x) := ∃ a b, R a b ∧ a x = j ∧ b x = i
  let M (x) : Matrix (β x) (α x) K := .of fun i j => if S x i j then 1 else 0
  have one {a b} (hab : R a b) (x) : M x (b x) (a x) = 1 :=
    ite_eq_left ⟨a,b,hab,rfl,rfl⟩
  have unique {x i i' j j'} (e : M x i j ≠ 0) (f : M x i' j' ≠ 0) : i = i' ↔ j = j' := by
    have : S x i j := not_not.mp fun ne => e (ite_eq_right ne)
    obtain ⟨a,b,hab,rfl,rfl⟩ := this
    have : S x i' j' := not_not.mp fun ne => f (ite_eq_right ne)
    obtain ⟨a',b',hab',rfl,rfl⟩ := this
    simpa only [Format.legs_id_eqAt] using (r.fmt hab hab' x).symm
  refine ⟨M,fun x => τ.op_monomial (fun _ _ _ e f => (unique e f).mpr rfl)
      (fun _ _ _ e f => (unique e f).mp rfl) ?_, ?_⟩
  · intro i j
    simp only [M, Matrix.of_apply]
    split <;> simp
  funext b
  simp only [legMap, finprod_eq_prod_of_fintype]
  have nz {a} (ha : (∏ x, M x (b x) (a x)) * t a ≠ 0) : R a b := by
    obtain ⟨hne,ht⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨b',hb'⟩ := r.left a ht
    have he : b = b' := funext fun x =>
      (unique (Finset.prod_ne_zero_iff.mp hne x (Finset.mem_univ x))
        ((one hb' x).symm ▸ one_ne_zero)).mpr rfl
    exact he.symm ▸ hb'
  by_cases hb : ∃ a, R a b
  · obtain ⟨a,ha⟩ := hb
    rw [finsum_eq_single _ a]
    · simpa [one ha] using r.coeff ha
    exact fun a' hne => not_ne_iff.mp fun hn => hne (r.left_unique (nz hn) ha)
  have : u b = 0 := not_ne_iff.mp fun hu => hb (r.right b hu)
  have z (a) : (∏ x, M x (b x) (a x)) * t a = 0 :=
    not_ne_iff.mp fun hn => hb ⟨a,nz hn⟩
  simp [z,this]

end

/-- Relation on tests. -/
def LR' (τ : Tariff K) (s v : Test X K) : Prop :=
  ∀ {α β : X → Type} [∀ x, Finite (α x)] [∀ x, Finite (β x)]
    (t : (∀ x, α x) → K) (u : (∀ x, β x) → K),
    s = Test.mk (.legs id) t → v = Test.mk (.legs id) u → LR τ t u

theorem lrMk {α β : X → Type} [∀ x, Finite (α x)] [∀ x, Finite (β x)]
    {t : (∀ x, α x) → K} {u : (∀ x, β x) → K}
    (h : LR τ t u) : LR' τ (Test.mk (.legs id) t) (Test.mk (.legs id) u) :=
  fun _ _ e f => (LR.refl e.symm).trans (h.trans (LR.refl f))

section Step

variable {α β γ : Type} (x : X) (C : Format X γ)

abbrev Slot (x : X) (C : Format X γ) (α : Type) (y : X) :=
  ((y = x) → α) × C.Key y

def slot (p : α × γ) (y : X) : Slot x C α y := (fun _ => p.1, C.key y p.2)

theorem enc :
    ((Format.single x).prod C).Encodes (.legs id) (slot (α := α) x C) := by
  intro y a b
  simp [slot, funext_iff]

theorem step [Finite α] [Finite β] [Finite γ]
    (t : α × γ → K) (M : Matrix β α K) (h : τ.op M ≤ 0) :
    LR' τ (Test.mk ((Format.single x).prod C) t)
      (Test.mk ((Format.single x).prod C) (act M t)) := by
  classical
  let := Fintype.ofFinite X
  let F (y) : Matrix (y = x → β) (y = x → α) K :=
    .of fun b a => if e : y = x then M (b e) (a e) else 1
  let N (y) : Matrix (Slot x C β y) (Slot x C α y) K := outerM (F y) 1
  have sim : Simulates (piM N) (outerM M (1 : Matrix γ γ K)) (slot x C) (slot x C) := by
    have coeff (b : ∀ y, Slot x C β y) (a) :
        piM N b (slot x C a) =
          M ((b x).1 rfl) a.1 *
          if (∀ y, (b y).2 = C.key y a.2) then 1 else 0 := by
      simp only [piM_apply, N, slot, outerM_apply, Matrix.one_apply, F, Matrix.of_apply,
        finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]
      congr 1
      · rw [Finset.prod_eq_single_of_mem x (Finset.mem_univ _) (fun _ _ hy => dite_eq_right hy)]
        exact dite_eq_left rfl
      · split
        · rename_i e; simp [e]
        · rename_i e; obtain ⟨y,hy⟩ := not_forall.mp e
          exact Finset.prod_eq_zero (Finset.mem_univ y) (ite_eq_right hy)
    constructor
    · intro b a
      have e : (∀ y, (slot x C b y).2 = C.key y a.2) ↔ b.2 = a.2 := by
        simp only [slot, Format.key_eq]
        exact ⟨C.sep, fun ha => by simp [ha]⟩
      simp only [coeff, e, outerM_apply, Matrix.one_apply]
      rfl
    · intro b hb a
      rw [coeff, ite_eq_right, mul_zero]
      intro e
      refine hb ⟨((b x).1 rfl,a.2), funext fun y => Prod.ext ?_ (e y).symm⟩
      funext hy
      subst y
      rfl
  rw [(enc x C).mk t, (enc x C).mk (act M t)]
  apply lrMk
  refine ⟨N, ?_, ?_⟩
  · intro y
    refine (τ.op_outer_one _).trans ?_
    by_cases e : y = x
    · have inj {δ : Type} : Function.Injective (fun f : y = x → δ => f e) :=
        fun _ _ he => funext fun _ => he
      have : F y = M.submatrix (fun f => f e) (fun f => f e) :=
        Matrix.ext fun _ _ => dite_eq_left e
      rw [this]
      exact (τ.op_submatrix M inj inj).trans h
    · apply τ.op_monomial
      · exact fun _ _ _ _ _ => funext fun hy => (e hy).elim
      · exact fun _ _ _ _ _ => funext fun hy => (e hy).elim
      · simp [F,e]
  · rw [← onVec_piM, sim.onVec_pad (enc x C).injective (enc x C).injective, onVec_outer_one]

end Step

theorem to_lr {s v : Test X K} (h : Test.Restricts τ s v) : LR' τ s v := by
  induction h with
  | refl => exact fun _ _ e f => LR.refl (e.symm.trans f)
  | @trans s t v _ _ ih ik =>
    induction t using Test.ind_legs with
    | h u =>
      exact fun a b e f => (ih a u e rfl).trans (ik u b rfl f)
  | step x C t M h => exact Tensor.step x C t M h

public theorem Test.restricts_legs_iff
    {α β : X → Type} [∀ x, Finite (α x)] [∀ x, Finite (β x)]
    {t : (∀ x, α x) → K} {u : (∀ x, β x) → K} :
    Test.Restricts τ (Test.mk (.legs id) t) (Test.mk (.legs id) u) ↔
    ∃ M : ∀ x, Matrix (β x) (α x) K, (∀ x, τ.op (M x) ≤ 0) ∧ legMap M t = u := by
  constructor
  · intro h; exact to_lr h t u rfl rfl
  · rintro ⟨M,h,rfl⟩; exact .legMap id M h t

end OAI.NumberTheory.Langlands.Tensor
