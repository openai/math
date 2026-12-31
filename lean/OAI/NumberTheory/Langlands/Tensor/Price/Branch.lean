module

public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI
import OAI.NumberTheory.Langlands.Tensor.Price.Tap
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Copy

/-!
# Branching estimates for scored prices

A tensor with a tag readable on the support (at some sites)
is estimated in terms of its tag slices: ordinary sum bound one
way; copy the tag to all sites and pay for it, the other way.
For geometric/nonarchimedean prices.
-/

public section
namespace OAI.NumberTheory.Langlands.Tensor.Price

set_option autoImplicit false

variable {X K α : Type} [Field K] [Finite α] {p : Price X K} {τ : Tariff K}
    {A : Format X α} {σ : α → ℝ}

lemma ScoreLaw.relabel (h : p.ScoreLaw τ) {β : Type} [Finite β]
    {B : Format X β} {σ' : β → ℝ} {a : α → K} {b : β → K}
    (hσ : A.LocalSum σ)
    (e : α ≃ β) (he : ∀ x i j, B.eqAt x (e i) (e j) ↔ A.eqAt x i j)
    (hb : ∀ i, b (e i) = a i) (hs : ∀ i, σ' (e i) = σ i) :
    p.score A a σ = p.score B b σ' := by
  have hm : B.LocalSum (fun j => σ (e.symm j)) :=
    hσ.comp _ fun x => ⟨x, fun i j hij => (he ..).mp (by simpa using hij)⟩
  exact h.pad e ⟨he, hb, fun j hj => (hj (e.surjective j)).elim⟩ hσ
    (hm.congr fun j => by rw [← hs, e.apply_symm_apply]) (fun i _ => (hs i).symm)

variable {s t : Finset X} {ι : Type} [Finite ι]

lemma ScoreLaw.diag_prod (h : p.ScoreLaw τ) (ht : t.Nonempty) (hA : A.On t)
    (b : ι → α → K) (hσ : A.LocalSum σ) :
    p.score ((Format.diag t ht).prod A) (fun z => b z.1 z.2) (fun z => σ z.2) =
      soft (p.width τ t + τ.side) (fun i => p.score A (b i) σ) := by
  rw [← h.direct t ht (fun _ => A) (fun _ => hA) b _ (fun _ => hσ)]
  let e : ι × α ≃ (Σ _ : ι, α) :=
    ⟨fun z => ⟨z.1,z.2⟩, fun z => (z.1,z.2), fun _ => rfl, fun _ => rfl⟩
  refine h.relabel (hσ.comp Prod.snd fun x => ⟨x, fun _ _ k => k.2⟩) e ?_
    (fun _ => rfl) (fun _ => rfl)
  rintro x ⟨i,a⟩ ⟨j,b⟩
  simp only [e, Equiv.coe_fn_mk, Format.prod_eqAt, Format.diag_eqAt]
  by_cases hx : x ∈ t
  · by_cases he : i = j
    · subst j; simp
    refine ⟨fun k => False.elim (he (Format.direct_eqAt_tag _ _ _ _ _ _ _ hx k)),
      fun k => (he (k.1 hx)).elim⟩
  · exact ⟨fun _ => ⟨fun h => (hx h).elim, hA hx _ _⟩, fun _ h => (hx h).elim⟩

lemma ScoreLaw.tag_le (h : p.ScoreLaw τ) (hn : τ.side = 0) (hs : s.Nonempty)
    (a : α → K) (hσ : A.LocalSum σ) (f : α → ι)
    (hf : ∀ x ∈ s, ∀ i j, a i ≠ 0 → a j ≠ 0 → A.eqAt x i j → f i = f j) :
    p.score ((Format.diag s hs).prod A)
      (fun z => {i | f i = z.1}.indicator a z.2) (fun z => σ z.2) ≤ p.score A a σ := by
  classical
  let g i := (f i, i)
  have e (z : ι × α) : {i | f i = z.1}.indicator a z.2 =
      ∑ᶠ i : {i // g i = z}, a i := by
    obtain ⟨k, j⟩ := z
    by_cases hj : f j = k
    · subst k
      let i : {i // g i = (f j,j)} := ⟨j,rfl⟩
      rw [finsum_eq_single _ i]
      · simp [i]
      · exact fun l hl => False.elim (hl (Subtype.ext (congrArg Prod.snd l.prop)))
    · have : IsEmpty {i // g i = (k,j)} := ⟨by rintro ⟨i, he⟩; cases he; exact hj rfl⟩
      let := Fintype.ofFinite α
      simp [hj, finsum_eq_sum_of_fintype]
  simp_rw [e]
  exact h.push_le hn _ a g _ hσ
    (fun x i j hi hj hij => ⟨fun hx => hf x hx i j hi hj hij, hij⟩)
    (fun _ _ => le_rfl)

theorem Law.score_branch [ScoreAPI] (h : p.Law τ) (hn : τ.side = 0)
    (hs : s.Nonempty) (hst : s ⊆ t) (hA : A.On t)
    (a : α → K) (hσ : A.LocalSum σ) (f : α → ι)
    (hf : ∀ x ∈ s, ∀ i j, a i ≠ 0 → a j ≠ 0 → A.eqAt x i j → f i = f j) :
    let q := soft (p.width τ t) (fun k => p.score A ({i | f i = k}.indicator a) σ)
    p.score A a σ ≤ q ∧
      q ≤ p.score A a σ + ↑((p.width τ t - p.width τ s) * Real.log (Nat.card ι)) := by
  dsimp only
  let b k := {i | f i = k}.indicator a
  have ht := hs.mono hst
  constructor
  · have e : (fun i => ∑ᶠ k, b k i) = a := by
      funext i
      rw [finsum_eq_single _ (f i)]
      · simp [b]
      · intro k hk
        simp [b, Ne.symm hk]
    have := h.score.sum_le t ht hA b hσ
    rwa [e, hn, mul_zero, add_zero] at this
  · have e := h.score.diag_prod ht hA b hσ
    rw [hn, add_zero] at e
    refine e.ge.trans ((h.score_tap hs hst (fun A a => h.copy hn hs hst A a) _
      (hσ.comp Prod.snd fun x => ⟨x, fun _ _ k => k.2⟩)).trans ?_)
    exact add_le_add (h.score.tag_le hn hs a hσ f hf) le_rfl

end OAI.NumberTheory.Langlands.Tensor.Price
