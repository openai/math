module

public import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Direct

import OAI.NumberTheory.Langlands.Tensor.Pure
import OAI.NumberTheory.Langlands.Tensor.Diag

/-! # Nonarchimedean local operations: separable arrays and matrix cost -/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β γ : Type} [Field K]

namespace Price.ScoreProof

variable {τ : Tariff K} {p : Price X K} (hp : p.Law τ)
variable [Finite α]
include hp

lemma single_eq [Nonempty α] (hz : τ.side = 0) (x : X) (t : α → K) (σ : α → ℝ) :
    ∃ i, p.score (.single x) t σ = τ.charge (t i) + σ i := by
  rw [Format.single, diag hp, hp.width_singleton, hz, add_zero]
  obtain ⟨i, hi⟩ := soft_exists (w := 0) le_rfl (fun i => τ.charge (t i) + σ i)
  exact ⟨i, le_antisymm (by simpa using hi) (le_soft 0 (fun i => τ.charge (t i) + σ i) i)⟩

lemma sep (hz : τ.side = 0) {A : Format X α} {t : α → K} {σ}
    (hf : A.IsFull) (ht : A.Sep t) (hσ : A.LocalSum σ) :
    p.score A t σ = ⨆ i, τ.charge (t i) + ↑(σ i) := by
  refine le_antisymm ?_ (ciSup_le' (entry_le hp _ _ _))
  by_cases he : t = 0
  · rw [(bot_iff hp).mpr he]; exact bot_le
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  suffices ∃ j, p.score A t σ = τ.charge (t j) + σ j by
    obtain ⟨j, e⟩ := this
    exact e.le.trans (le_ciSup (Set.finite_range (fun i => τ.charge (t i) + σ i)).bddAbove j)
  let s := A.support
  rcases Finset.eq_empty_or_nonempty s with hs|hs
  · have : Subsingleton α := ⟨fun _ _ => A.sep fun y => A.on_support
      (show y ∉ s by simp [hs]) _ _⟩
    refine ⟨i, ?_⟩
    conv_lhs => rw [show σ = fun _ => σ i from funext fun _ => congrArg _ (Subsingleton.elim ..)]
    rw [const hp, ← hp.scalar]
    congr 1
    symm
    apply p.eval_pad (fun _ => i)
    · simp
    · exact fun _ => rfl
    · exact fun _ h => (h ⟨(),Subsingleton.elim ..⟩).elim
  have : Nonempty α := ⟨i⟩
  have ho : A.On s := A.on_support
  obtain ⟨d, f, ef⟩ := ht.factor hf ho
  obtain ⟨c, hc, ec⟩ := hσ.distribute hs ho
  let ρ x := A.byKey x (c x) (hc x)
  let r : ↥s → X := Subtype.val
  have cover : ∀ x ∈ A.support, x ∈ Set.range r := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  let e := Equiv.ofBijective (A.code r)
    ⟨A.code_injective r cover, hf.surjective_code r Subtype.val_injective⟩
  have et j : d * ∏ x, f x (e j x) = t j := (ef j).symm
  have eσ j : σ j = ∑ x, ρ (r x) (e j x) := by
    change _ = ∑ x : ↥s, c x j
    rw [← ec j, ← Finset.sum_attach s]
    rfl
  have hρ := fun x => Format.LocalSum.single (r x) (ρ (r x))
  have eq : p.score A t σ =
      p.score (Format.pi (fun x => Format.single (r x)))
        (fun k => d * ∏ x, f x (k x)) (fun k => ∑ x, ρ (r x) (k x)) :=
    equiv hp hσ (pi_local hρ) e (A.code_fmt r cover) et eσ
  choose k hk using fun x => single_eq hp hz (r x) (f x) (ρ (r x))
  obtain ⟨j, rfl⟩ := e.surjective k
  refine ⟨j, ?_⟩
  rw [eq, scalar_mul hp, pi' hp _ _ _ hρ, ← et j, eσ j]
  simp only [hk, Finset.sum_add_distrib, Tariff.charge_mul, Tariff.charge_prod, WithBot.coe_sum,
    add_assoc]

/-! Matrix rule. The arbitrary spectator-dependent scores require care.
For a single window and constant bound on matrix entries relevant to
that window on support, we are free to zero out larger matrix entries.
Apply to sectors of powers. -/

variable [Finite β] [Finite γ]

/-- Truncation for a window, allowing zipped/unzipped format. First a
lemma without zipping. -/
lemma matrix_window (hz : τ.side = 0) (x : X) (C : Format X γ)
    (M : Matrix β α K) (t : α × γ → K)
    (P : Set (β × γ)) (hP : ((Format.single x).prod C).IsBox P)
    (s : ℝ) (d : WithBot ℝ)
    (h : ∀ i j k, t (i,k) ≠ 0 → (j,k) ∈ P → τ.charge (M j i) + s ≤ d) :
    p.eval ((Format.single x).prod C) (P.indicator (act M t)) + s ≤
      p.eval ((Format.single x).prod C) t + d := by
  let N := Matrix.of fun j i => if τ.charge (M j i) + s ≤ d then M j i else 0
  have : P.indicator (act M t) = P.indicator (act N t) := by
    ext ⟨j,k⟩
    by_cases hp : (j,k) ∈ P
    swap; · simp [hp]
    rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    unfold act
    congr 1
    funext i
    by_cases hi : t (i,k) = 0
    · simp [hi]
    · simp [N, h i j k hi hp]
  rw [this]
  refine (add_le_add_left ((hp.mask hP _).trans (hp.matrix x N C t)) _).trans ?_
  rw [add_assoc]
  apply add_le_add_right
  rw [τ.op_nonarch hz, τ.vec_eq, ← soft_add, soft_le_nonpos hz.le]
  intro z
  dsimp [N]
  split
  · assumption
  · simp

lemma matrix_le (hz : τ.side = 0) (x : X) {C : Format X γ}
    (t : α × γ → K) (M : Matrix β α K) {σ} (ψ : β × γ → ℝ) (c : WithBot ℝ)
    (hσ : ((Format.single x).prod C).LocalSum σ)
    (h : ∀ i j k, t (i, k) ≠ 0 →
        τ.charge (M j i) + ψ (j, k) ≤ ↑(σ (i, k)) + c) :
    p.score ((Format.single x).prod C) (act M t) ψ ≤
      p.score ((Format.single x).prod C) t σ + c := by
  let A : Format X (α × γ) := (Format.single x).prod C
  apply upper_hist hp A
  intro ι _ _ W
  let N : Matrix (ι → β) (ι → α) K := Matrix.of fun j i => ∏ a, M (j a) (i a)
  let u (l : Hist A ι) (z : (ι → α) × (ι → γ)) := piece A t (rep l) (zip z.1 z.2)
  let v l (b : ι → β × γ) := act N (u l) (fst b, snd b)
  refine ⟨v, ?_, ?_⟩
  · classical
    let := Fintype.ofFinite (Hist A ι)
    let := Fintype.ofFinite α
    have eu (i k) : ∑ l, u l (i,k) = tp t (zip i k) := by
      simpa [u, finsum_eq_sum_of_fintype] using split A t (zip i k)
    intro b
    simp only [v, tp, act, finsum_eq_sum_of_fintype]
    rw [Finset.sum_comm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, eu, Finset.prod_mul_distrib]
    rfl
  intro l
  let P : Set ((ι → β) × (ι → γ)) := {z | zip z.1 z.2 ∈ W.set}
  have hp' : ((Format.single x).prod (fmt C ι)).IsBox P := by
    intro z hz
    apply W.box
    intro y
    obtain ⟨_, hw, e⟩ := hz y
    exact ⟨_, hw, fun a => ⟨fun hy => congrFun (e.1 hy) a, e.2 a⟩⟩
  have : (fun z : (ι → β) × (ι → γ) => W.set.indicator (v l) (zip z.1 z.2)) =
      P.indicator (act N (u l)) := by
    funext z
    by_cases h : z ∈ P
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show zip z.1 z.2 ∈ W.set from h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show zip z.1 z.2 ∉ W.set from h)]
  rw [smul_add]
  refine le_trans ?_ (add_le_add_left (lower_split hp t (rep l) hσ) _)
  rw [cost, unzip_single, this, unzip_single x C (piece A t (rep l)), add_assoc]
  refine matrix_window hp hz x (fmt C ι) N (u l) P hp' _ _ ?_
  intro i j k hi hj
  have hm : zip i k ∈ A.sector (rep l) := by
    by_contra hn
    exact hi (Set.indicator_of_notMem hn _)
  change piece A t (rep l) (zip i k) ≠ 0 at hi
  rw [piece, Set.indicator_of_mem hm, tp_ne_zero] at hi
  refine (add_le_add_right (WithBot.coe_le_coe.mpr (W.le (zip j k) hj)) _).trans ?_
  have eq : sp σ (zip i k) = sp σ (rep l) := by
    simpa [sp, finsum_eq_sum_of_fintype] using hσ.sum_eq hm
  rw [← eq]
  simp only [N, Matrix.of_apply, τ.charge_prod, sp, WithBot.coe_sum]
  have : Fintype.card ι • c = ∑ _ : ι, c := by simp
  rw [this, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => h (i a) (j a) (k a) (hi a)

end Price.ScoreProof
end OAI.NumberTheory.Langlands.Tensor
