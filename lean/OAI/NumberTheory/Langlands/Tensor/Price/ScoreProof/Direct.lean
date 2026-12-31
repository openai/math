module

public import OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof.Product

/-! # Scored direct sums -/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof

variable {X K κ ι : Type} [Field K] {p : Price X K} {τ : Tariff K}
variable {α : κ → Type}

def inject (k : ι → κ) (j : ∀ i, α (k i)) : ι → Sigma α :=
  fun i => ⟨k i, j i⟩

lemma soft_swap {β γ : Type} [Finite β] [Finite γ] (w : ℝ)
    (f : β → γ → WithBot ℝ) :
    soft w (fun i => soft w (f i)) = soft w (fun j => soft w (fun i => f i j)) :=
  (soft_prod w (fun z => f z.1 z.2)).symm.trans
    ((soft_equiv (Equiv.prodComm ..) (fun _ => rfl)).trans
      (soft_prod w (fun z => f z.2 z.1)))

variable (hp : p.Law τ)
variable (s : Finset X) (hs : s.Nonempty) (A : ∀ i, Format X (α i))
variable (hA : ∀ i, (A i).On s)

local notation "B" => Format.direct s hs A hA
local notation "w" => p.width τ s + τ.side
local notation "v" => p.width τ s + (s.card + 1) * τ.side

def words [Finite ι] (k : ι → κ) := Format.pi fun i => A (k i)

section Eval
variable [Finite ι]

lemma inject_fmt (x) (k : ι → κ) (a b) :
    (fmt B ι).eqAt x (inject k a) (inject k b) ↔ (words A k).eqAt x a b :=
  forall_congr' fun _ => Format.direct_eqAt_same ..

include hA in
lemma words_on (k : ι → κ) : (words A k).On s :=
  fun _ hx _ _ _ => hA _ hx _ _

include hp

lemma eval_words [Finite κ] [∀ i, Finite (α i)] (t : (ι → Sigma α) → K) :
    p.eval (fmt B ι) t =
      soft (w) (fun k => p.eval (words A k) (fun j => t (inject k j))) := by
  rw [← hp.direct s hs _ (words_on s A hA)]
  symm
  apply p.eval_equiv ⟨fun z => inject z.1 z.2, fun j => ⟨fun i => (j i).1, fun i => (j i).2⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rintro x ⟨k, a⟩ ⟨l, b⟩
    by_cases hx : x ∈ s
    swap
    · exact iff_of_true (fun i => Format.on_direct s hs A hA hx _ _)
        (fun h => (hx h).elim)
    change (fmt B ι).eqAt x (inject k a) (inject l b) ↔ _
    constructor
    · intro h
      have : k = l := funext fun i => Format.direct_eqAt_tag s hs A hA x _ _ hx (h i)
      subst l
      exact (Format.direct_eqAt_same ..).mpr ((inject_fmt ..).mp h)
    · intro h
      have : k = l := Format.direct_eqAt_tag s hs _ _ x _ _ hx h
      subst l
      exact (inject_fmt ..).mpr ((Format.direct_eqAt_same ..).mp h)
  · exact fun _ => rfl

end Eval

variable [Finite κ] [∀ i, Finite (α i)]
variable (t : ∀ i, α i → K) (σ : ∀ i, α i → ℝ)
variable (hσ : ∀ i, (A i).LocalSum (σ i))

local notation "u" => (fun j : Sigma α => t (Sigma.fst j) (Sigma.snd j))
local notation "ψ" => (fun j : Sigma α => σ (Sigma.fst j) (Sigma.snd j))
local notation "F" => soft (w) (fun i => p.score (A i) (t i) (σ i))
local notation "err" a:arg n:arg => a * (Nat.card (Sigma α) : ℝ) * Real.log (2 * n)

include hp hσ

lemma powered_words [Fintype ι] :
    Fintype.card ι • F =
      soft (w) (fun k : ι → κ => p.score (words A k) (fun j => tp u (inject k j))
        (fun j => sp ψ (inject k j))) := by
  rw [soft_pow (add_nonneg (hp.width_nonneg s) τ.side_nonneg)]
  exact soft_equiv (Equiv.refl _) fun k =>
    (pi' hp _ _ _ fun i => hσ (k i)).symm

/-- Restrict a box to each tag word. -/
lemma direct_upper : p.score B u ψ ≤ F := by
  apply score_upper
  intro ι _ _ W
  rw [powered_words hp s A t σ hσ, cost, eval_words hp, ← soft_add]
  apply soft_mono
  intro k
  let V : Window (words A k) (fun j => sp ψ (inject k j)) :=
    { set := inject k ⁻¹' W.set
      value := W.value
      box := by
        intro j hj
        apply W.box
        intro x
        obtain ⟨_, h, e⟩ := hj x
        exact ⟨_, h, (inject_fmt ..).mpr e⟩
      le := fun _ h => W.le _ h }
  refine le_trans ?_ (lower_base hp _ V)
  have : V.set.indicator (fun j => tp u (inject k j)) =
      fun j => W.set.indicator (tp u) (inject k j) := by
    classical
    funext j
    simp [Set.indicator, V]
  rw [cost, this]

/-- Conversely, split each word by sectors of the whole format. This lets
us forget the scores within a sector (constant there), and then rejoin
all words by the ordinary direct-sum rule, with two polynomial errors. -/
lemma direct_lower_err [Fintype ι] [Nonempty ι] :
    Fintype.card ι • F ≤
      Fintype.card ι • p.score B u ψ + ↑(err ((w) + (v)) (Fintype.card ι)) := by
  have valid : (B).LocalSum ψ := Format.LocalSum.direct s hs hA hσ
  let P (h : Hist B ι) := piece B u (rep h)
  let val (h : Hist B ι) := sp ψ (rep h)
  let R (k : ι → κ) (h : Hist B ι) :=
    p.eval (words A k) (fun j => P h (inject k j)) + val h
  have word (k : ι → κ) :
      p.score (words A k) (fun j => tp u (inject k j)) (fun j => sp ψ (inject k j)) ≤
        soft (w) (R k) + ↑(err (v) (Fintype.card ι)) := by
    rw [show (fun j => tp u (inject k j)) = fun j => ∑ᶠ h, P h (inject k j)
      from funext fun _ => (split ..).symm]
    refine (sum_le hp s hs (words_on s A hA k) _ (pi_local (fun i => hσ (k i)))).trans ?_
    have hv : 0 ≤ (v) :=
      add_nonneg (hp.width_nonneg s) (mul_nonneg (by positivity) τ.side_nonneg)
    apply hist_soft_le hv
    intro h
    refine le_trans ?_ (le_soft (w) (R k) h)
    apply score_upper_const hp
    intro j hj
    have : inject k j ∈ (B).sector (rep h) := by
      by_contra hn
      exact hj (Set.indicator_of_notMem hn _)
    change sp ψ (inject k j) ≤ sp ψ (rep h)
    simpa [sp, finsum_eq_sum_of_fintype] using (valid.sum_eq this).le
  rw [powered_words hp s A t σ hσ]
  refine (soft_mono word).trans ?_
  conv_rhs => rw [add_mul, add_mul, WithBot.coe_add, ← add_assoc]
  rw [soft_add, soft_swap]
  refine add_le_add_left (hist_soft_le (add_nonneg (hp.width_nonneg s) τ.side_nonneg) ?_) _
  intro h
  refine le_trans ?_ (lower_split hp u (rep h) valid)
  rw [eval_words hp, ← soft_add]

lemma direct : p.score B u ψ = F := by
  refine le_antisymm (direct_upper hp s hs A hA t σ hσ)
    (eliminate _ _ (((w) + (v)) * Nat.card (Sigma α)) 2 (by norm_num) ?_)
  intro n hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [Fintype.card_fin] using direct_lower_err (ι := Fin n) hp s hs A hA t σ hσ

omit hσ in
lemma diag (t : κ → K) (σ : κ → ℝ) :
    p.score (.diag s hs) t σ = soft (w) (fun i => τ.charge (t i) + σ i) := by
  let A' (_ : κ) : Format X Unit := .triv
  have hA' i : (A' i).On s := fun _ _ _ _ => trivial
  let ρ i (_ : Unit) := σ i
  have hρ i : (A' i).LocalSum (ρ i) := .const _
  refine Eq.trans ?_ ((direct hp s hs A' hA' (fun i _ => t i) ρ hρ).trans ?_)
  · refine equiv hp (.diag ..) (Format.LocalSum.direct s hs hA' hρ)
      ⟨fun i => ⟨i, ()⟩, Sigma.fst, fun _ => rfl, fun _ => rfl⟩ ?_ (fun _ => rfl) (fun _ => rfl)
    intro x i j
    refine ⟨fun h hx => Format.direct_eqAt_tag s hs A' hA' x _ _ hx h, fun h hx => ?_⟩
    cases h hx
    exact ⟨_, _, _, rfl, rfl, trivial⟩
  · simp [ρ, const hp, A', hp.scalar]

end OAI.NumberTheory.Langlands.Tensor.Price.ScoreProof
