module

public import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Product

/-! # Deterministic local maps and contraction -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof

variable {X K α β γ ι : Type} [Field K] {p : Price X K} {τ : Tariff K}

def respect (A : Format X α) (B : Format X β) (t : α → K) (f : α → β) : Prop :=
  ∀ x i j, t i ≠ 0 → t j ≠ 0 → A.eqAt x i j → B.eqAt x (f i) (f j)

variable [Finite α]

lemma send_add [Finite ι] (f : α → β) (u : ι → α → K) (j : β) :
    ∑ᶠ l, pushArray f (u l) j = pushArray f (fun i => ∑ᶠ l, u l i) j := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite ι
  simp only [pushArray, finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

omit [Finite α] in
lemma send_wit {f : α → β} {t : α → K} {j : β} (h : pushArray f t j ≠ 0) :
    ∃ i, f i = j ∧ t i ≠ 0 := by
  contrapose! h
  unfold pushArray
  rw [show (fun i : {i // f i = j} => t i) = fun _ => 0 from funext fun i => h _ i.2]
  simp

lemma tp_send [Fintype ι] (f : α → β) (t : α → K) (j : ι → β) :
    tp (pushArray f t) j = pushArray (fun i => f ∘ i) (tp t) j := by
  classical
  let := Fintype.ofFinite α
  let e : (∀ a, {i // f i = j a}) ≃ {i // f ∘ i = j} :=
    ⟨fun g => ⟨fun a => (g a).1, funext fun a => (g a).2⟩,
     fun i a => ⟨i.1 a, congrFun i.2 a⟩,
     fun _ => rfl, fun _ => rfl⟩
  simp only [tp, pushArray, finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable [Finite β] (hp : p.Law τ) (hok : τ.side = 0)
include hp hok

lemma push_le {A : Format X α} (B : Format X β) (t : α → K) (f : α → β)
    {σ} (ψ : β → ℝ) (hσ : A.LocalSum σ)
    (hf : respect A B t f) (hs : ∀ i, t i ≠ 0 → ψ (f i) ≤ σ i) :
    p.score B (pushArray f t) ψ ≤ p.score A t σ := by
  apply upper_hist hp A
  intro ι _ _ W
  let g (i : ι → α) := f ∘ i
  let u (l : Hist A ι) := piece A t (rep l)
  refine ⟨fun l => pushArray g (u l), fun j => ?_, ?_⟩
  · rw [send_add, tp_send, show (fun i => ∑ᶠ l, u l i) = tp t from funext (split A t)]
  intro l
  by_cases hz : W.set.indicator (pushArray g (u l)) = 0
  · rw [cost, hp.bot_iff.mpr hz, WithBot.bot_add]; exact bot_le
  obtain ⟨j, hj, hj'⟩ := indicator_ne_zero hz
  obtain ⟨i, rfl, hi⟩ := send_wit hj'
  have nz (k) (hk : u l k ≠ 0) : k ∈ A.sector (rep l) ∧ ∀ a, t (k a) ≠ 0 := by
    by_cases hm : k ∈ A.sector (rep l)
    · change piece A t (rep l) k ≠ 0 at hk
      rw [piece, Set.indicator_of_mem hm, tp_ne_zero] at hk
      exact ⟨hm, hk⟩
    · exact (hk (Set.indicator_of_notMem hm _)).elim
  have hg : respect (fmt A ι) (fmt B ι) (u l) g :=
    fun x _ _ h1 h2 e a => hf x _ _ ((nz _ h1).2 a) ((nz _ h2).2 a) (e a)
  refine le_trans ?_ (lower_split hp t (rep l) hσ)
  refine add_le_add ((hp.mask W.box _).trans (hp.pushArray_support hok _ _ hg))
    (WithBot.coe_le_coe.mpr ((W.le _ hj).trans ?_))
  have : sp σ i = sp σ (rep l) := by
    simpa [sp, finsum_eq_sum_of_fintype] using hσ.sum_eq (nz i hi).1
  rw [← this]
  exact Finset.sum_le_sum fun a _ => hs _ ((nz i hi).2 a)

lemma contract [Finite γ] {A : Format X α} {B : Format X β} {C : Format X γ}
    (t : α × γ → K) (u : γ × β → K) {σ ψ} (ω : α × β → ℝ)
    (hσ : (A.prod C).LocalSum σ) (hψ : (C.prod B).LocalSum ψ)
    (h : ∀ i j k, t (i, k) * u (k, j) ≠ 0 → ω (i, j) ≤ σ (i, k) + ψ (k, j)) :
    p.score (A.prod B) (fun z => ∑ᶠ k, t (z.1, k) * u (k, z.2)) ω ≤
      p.score (A.prod C) t σ + p.score (C.prod B) u ψ := by
  classical
  let f (z : (α × γ) × (γ × β)) := (z.1.1, z.2.2)
  let P : Set ((α × γ) × (γ × β)) := {z | z.1.2 = z.2.1}
  have hP : ((A.prod C).prod (C.prod B)).IsBox P := by
    intro z hz
    apply C.sep
    intro x
    obtain ⟨j, hj, e⟩ := hz x
    refine Format.eqAt_trans e.1.2 ?_
    rw [show j.1.2 = j.2.1 from hj]
    exact Format.eqAt_symm e.2.1
  let v := P.indicator (outer t u)
  have : pushArray f v = fun z => ∑ᶠ k, t (z.1,k) * u (k,z.2) := by
    have := Fintype.ofFinite α
    have := Fintype.ofFinite β
    have := Fintype.ofFinite γ
    funext z
    let e : γ × γ ≃ {i // f i = z} :=
      ⟨fun kl => ⟨((z.1,kl.1),(kl.2,z.2)), rfl⟩, fun i => (i.1.1.2, i.1.2.1),
       fun _ => rfl, by rintro ⟨_, rfl⟩; rfl⟩
    rw [pushArray, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← e.sum_comp,
      Fintype.sum_prod_type]
    simp [v, e, P, Set.indicator, outer]
  rw [← prod hp t u hσ hψ, ← this]
  refine le_trans ?_ (mask_le hp hP _ _)
  apply push_le hp hok _ v f _ (hσ.prod hψ)
  · exact fun _ _ _ _ _ e => ⟨e.1.1, e.2.2⟩
  · rintro ⟨⟨i,k⟩,⟨l,j⟩⟩ hn
    have : k = l := by
      by_contra hk
      exact hn (Set.indicator_of_notMem (show ((i,k),(l,j)) ∉ P from hk) _)
    subst l
    apply h
    simpa [v, Set.indicator, P, outer] using hn

end OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof
