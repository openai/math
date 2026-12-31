module

public import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Sector
public import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
public import OAI.NumberTheory.Langlands.Tensor.Product

/-! # Products, movement and sums -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof

variable {X K α β ι : Type} [Field K] {p : Price X K} {τ : Tariff K}

def fst (j : ι → α × β) : ι → α := fun i => (j i).1
def snd (j : ι → α × β) : ι → β := fun i => (j i).2
def zip (j : ι → α) (k : ι → β) (i : ι) := (j i, k i)

variable [Finite α] [Finite β] (hp : p.Law τ)

section Unzip
variable [Fintype ι]

lemma unzip (A : Format X α) (B : Format X β) (t : (ι → α × β) → K) :
    p.eval (fmt (A.prod B) ι) t =
      p.eval ((fmt A ι).prod (fmt B ι)) (fun j => t (zip j.1 j.2)) :=
  p.eval_equiv ⟨fun j => (fst j, snd j), fun j => zip j.1 j.2, fun _ => rfl, fun _ => rfl⟩
    (fun _ _ _ => forall_and.symm) (fun _ => rfl)

lemma unzip_single (x : X) (B : Format X β) (t : (ι → α × β) → K) :
    p.eval (fmt ((Format.single x).prod B) ι) t =
      p.eval ((Format.single x).prod (fmt B ι)) (fun j => t (zip j.1 j.2)) := by
  have : fmt (Format.single (α := α) x) ι = Format.single x := by
    exact Format.ext fun _ _ _ =>
      ⟨fun h e => funext (fun i => h i e), fun h i e => congrFun (h e) i⟩
  rw [unzip, this]

include hp

lemma eval_outer (A : Format X α) (B : Format X β)
    (t : (ι → α) → K) (u : (ι → β) → K) :
    p.eval (fmt (A.prod B) ι) (fun j => t (fst j) * u (snd j)) =
      p.eval (fmt A ι) t + p.eval (fmt B ι) u := by
  rw [unzip]
  exact hp.prod ..

end Unzip

include hp
lemma move (x y : X) (B : Format X β) (t : α × β → K) {σ}
    (hσ : ((Format.single x).prod B).LocalSum σ) :
    p.score ((Format.single y).prod B) t σ ≤
      p.score ((Format.single x).prod B) t σ + ↑(p.gap τ x y * Real.log (Nat.card α)) := by
  apply upper_split hp ((Format.single x).prod B)
  intro ι _ _ j _
  rw [smul_add]
  refine le_trans ?_ (add_le_add_left (lower_split hp t j hσ) _)
  rw [add_right_comm, unzip_single y, unzip_single x]
  refine add_le_add_left ((hp.move x y _ _).trans_eq ?_) _
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), Nat.cast_pow,
    Real.log_pow, ← WithBot.coe_nsmul, nsmul_eq_mul, mul_left_comm]

section Prod

variable {A : Format X α} {B : Format X β} {σ : α → ℝ} {ψ : β → ℝ}

lemma prod_upper (t : α → K) (u : β → K) (hσ : A.LocalSum σ) (hψ : B.LocalSum ψ) :
    p.score (A.prod B) (outer t u) (fun i => σ i.1 + ψ i.2) ≤
      p.score A t σ + p.score B u ψ := by
  apply upper_split hp (A.prod B)
  intro ι _ _ j _
  rw [smul_add]
  refine le_trans ?_ (add_le_add (lower_split hp t (fst j) hσ) (lower_split hp u (snd j) hψ))
  rw [add_add_add_comm, ← WithBot.coe_add, ← eval_outer hp]
  have : piece (A.prod B) (outer t u) j = ((A.prod B).sector j).indicator
      (fun k => piece A t (fst j) (fst k) * piece B u (snd j) (snd k)) := by
    funext k
    by_cases h : k ∈ (A.prod B).sector j
    swap; · simp [piece, h]
    have ha : fst k ∈ A.sector (fst j) := fun x =>
      (h x).imp fun _ e i => (e i).1
    have hb : snd k ∈ B.sector (snd j) := fun x =>
      (h x).imp fun _ e i => (e i).2
    simp [piece, ha, hb, h, tp, outer, Finset.prod_mul_distrib]
    rfl
  rw [this]
  refine add_le_add (hp.mask ((A.prod B).sector_isBox j) _) ?_
  rw [sp, Finset.sum_add_distrib]
  exact le_rfl

lemma lower_prod_win [Fintype ι] [Nonempty ι]
    (t : α → K) (u : β → K) (W : Win A σ ι) (V : Win B ψ ι) :
    cost p (tp t) W + cost p (tp u) V ≤
      Fintype.card ι • p.score (A.prod B) (outer t u) (fun i => σ i.1 + ψ i.2) := by
  let Z : Win (A.prod B) (fun i => σ i.1 + ψ i.2) ι :=
    { set := {j | fst j ∈ W.set ∧ snd j ∈ V.set}
      value := W.value + V.value
      box := by
        intro j hj
        constructor
        · apply W.box
          intro x
          obtain ⟨_, h, e⟩ := hj x
          exact ⟨_, h.1, fun i => (e i).1⟩
        · apply V.box
          intro x
          obtain ⟨_, h, e⟩ := hj x
          exact ⟨_, h.2, fun i => (e i).2⟩
      le := by
        intro j hj
        rw [sp, Finset.sum_add_distrib]
        exact add_le_add (W.le _ hj.1) (V.le _ hj.2) }
  refine le_of_eq_of_le ?_ (lower hp _ Z)
  have : Z.set.indicator (tp (outer t u)) =
      fun j => W.set.indicator (tp t) (fst j) * V.set.indicator (tp u) (snd j) := by
    classical
    funext j
    by_cases a : fst j ∈ W.set <;> by_cases b : snd j ∈ V.set <;> simp [Z, Set.indicator, a, b]
    exact Finset.prod_mul_distrib
  rw [cost, cost, cost, this, eval_outer hp, add_add_add_comm, ← WithBot.coe_add]

lemma prod (t : α → K) (u : β → K) (hσ : A.LocalSum σ) (hψ : B.LocalSum ψ) :
    p.score (A.prod B) (outer t u) (fun i => σ i.1 + ψ i.2) =
      p.score A t σ + p.score B u ψ := by
  refine le_antisymm (prod_upper hp t u hσ hψ) (upper_add _ ?_)
  intro b hb
  rw [add_comm]
  apply upper_add
  intro a ha
  rw [add_comm]
  obtain ⟨ι, _, _, W, hw⟩ := rate_rep.mp ha
  obtain ⟨κ, _, _, V, hv⟩ := rate_rep.mp hb
  obtain ⟨W', ew⟩ := repeat_win hp W t (Equiv.prodComm κ ι)
  obtain ⟨V', ev⟩ := repeat_win hp V u (Equiv.refl (ι × κ))
  refine (nsmul_le Fintype.card_pos).mp (le_trans ?_ (lower_prod_win hp t u W' V'))
  rw [Fintype.card_prod, smul_add, mul_smul, mul_smul, smul_comm, ew, ev]
  exact add_le_add ((nsmul_le Fintype.card_pos).mpr hw) ((nsmul_le Fintype.card_pos).mpr hv)

end Prod

omit hp in
lemma pi_local [Fintype ι] {α : ι → Type} {A : ∀ i, Format X (α i)} {σ : ∀ i, α i → ℝ}
    (h : ∀ i, (A i).LocalSum (σ i)) :
    (Format.pi A).LocalSum (fun j => ∑ i, σ i (j i)) := by
  simpa [finsum_eq_sum_of_fintype] using Format.LocalSum.pi h

lemma pi' [Fintype ι] {α : ι → Type} [∀ i, Finite (α i)]
    (A : ∀ i, Format X (α i)) (t : ∀ i, α i → K) (σ : ∀ i, α i → ℝ)
    (h : ∀ i, (A i).LocalSum (σ i)) :
    p.score (Format.pi A) (fun j => ∏ i, t i (j i)) (fun j => ∑ i, σ i (j i)) =
      ∑ i, p.score (A i) (t i) (σ i) := by
  revert ι
  apply Fintype.induction_empty_option
  · intro I J _ e ih α _ A t σ h
    let := Fintype.ofEquiv J e.symm
    have h' := fun i => h (e i)
    rw [← e.sum_comp (fun i => p.score (A i) (t i) (σ i)), ← ih _ _ _ h']
    refine equiv hp (pi_local h) (pi_local h') (Equiv.piCongrLeft' α e.symm) ?_ ?_ ?_
    · intro x j k
      simp only [Format.pi_eqAt]
      symm
      exact e.surjective.forall
    · exact fun j => e.prod_comp (fun i => t i (j i))
    · exact fun j => (e.sum_comp (fun i => σ i (j i))).symm
  · intro α _ A t σ _
    rw [Fintype.sum_empty]
    simp only [Fintype.sum_empty, Fintype.prod_empty, const hp, WithBot.coe_zero, add_zero]
    rw [← τ.charge_one, ← hp.scalar]
    apply p.eval_equiv (Equiv.ofUnique ..)
    · intro x a b
      cases Subsingleton.elim a b
      simp
    · exact fun _ => rfl
  · intro I _ ih α _ A t σ h
    have h' := fun i => h (some i)
    rw [Fintype.sum_option, ← ih _ _ _ h', ← prod hp _ _ (h none) (pi_local h')]
    refine equiv hp (pi_local h) ((h none).prod (pi_local h')) Equiv.piOptionEquivProd ?_ ?_ ?_
    · intro x a b
      simp only [Format.pi_eqAt, Format.prod_eqAt]
      symm
      exact Option.forall
    · exact fun a => (Fintype.prod_option (fun i => t i (a i))).symm
    · exact fun a => Fintype.sum_option (fun i => σ i (a i))

lemma pi [Finite ι] {α : ι → Type} [∀ i, Finite (α i)]
    (A : ∀ i, Format X (α i)) (t : ∀ i, α i → K) (σ : ∀ i, α i → ℝ)
    (h : ∀ i, (A i).LocalSum (σ i)) :
    p.score (Format.pi A) (fun j => ∏ᶠ i, t i (j i)) (fun j => ∑ᶠ i, σ i (j i)) =
      ∑ᶠ i, p.score (A i) (t i) (σ i) := by
  let := Fintype.ofFinite ι
  simp only [finprod_eq_prod_of_fintype, finsum_eq_sum_of_fintype]
  exact pi' hp A t σ h

omit hp in
lemma soft_pow {w : ℝ} (hw : 0 ≤ w) (f : α → WithBot ℝ) [Fintype ι] :
    Fintype.card ι • soft w f = soft w (fun j : ι → α => ∑ i, f (j i)) := by
  simpa using (soft_pi hw (fun _ : ι => f)).symm

lemma sum_le (s : Finset X) (hs : s.Nonempty) {A : Format X α}
    (hA : A.On s) (t : β → α → K) {σ} (hσ : A.LocalSum σ) :
    p.score A (fun i => ∑ᶠ k, t k i) σ ≤
      soft (p.width τ s + (s.card + 1) * τ.side) (fun k => p.score A (t k) σ) := by
  classical
  apply score_upper
  intro ι _ _ W
  let v (k : ι → β) (j : ι → α) := ∏ i, t (k i) (j i)
  have : W.set.indicator (tp fun i => ∑ᶠ k, t k i) =
      fun j => ∑ᶠ k, W.set.indicator (v k) j := by
    let := Fintype.ofFinite β
    funext j
    by_cases h : j ∈ W.set
    · simp only [Set.indicator_of_mem h, tp, finsum_eq_sum_of_fintype]
      exact Fintype.prod_sum (fun i k => t k (j i))
    · simp [h]
  have hw : 0 ≤ p.width τ s + (s.card + 1) * τ.side :=
    add_nonneg (hp.width_nonneg s) (mul_nonneg (by positivity) τ.side_nonneg)
  have hA' : (fmt A ι).On s := fun _ hx _ _ _ => hA hx _ _
  rw [soft_pow hw, cost, this]
  refine (add_le_add_left (hp.sum_le s hs hA' _) _).trans ?_
  rw [← soft_add]
  exact soft_mono fun k => (lower_base hp (v k) W).trans_eq
    (pi' hp (fun _ => A) _ _ (fun _ => hσ))

end OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof
