module

public import OAI.NumberTheory.Langlands.Tensor.Format.Hist
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Choices of sectors for scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

variable {X α : Type}

/-- The format for a powered tensor. -/
abbrev power (A : Format X α) (n : ℕ) :=
  Format.pi (fun _ : Fin n => A)

/-- A sector scheme: partition correct for pricing. Sector labels are
arbitrary. Permutation invariance suffices for polynomial growth. -/
structure Scheme (A : Format X α) (σ : α → ℝ) where
  Label (n : ℕ) : Type
  sector {n : ℕ} (j : Fin n → α) : Label n
  exchange {n} (j : Fin n → α) (e : Equiv.Perm (Fin n)) :
    sector (j ∘ e) = sector j
  box {n} (j : Fin n → α) :
    (power A n).IsBox {k | sector k = sector j}
  total {n} {j k : Fin n → α} : sector k = sector j →
    ∑ᶠ m, σ (k m) = ∑ᶠ m, σ (j m)

/-- Example: histogram for a leg set `Y`, placing legs in `X`. -/
def histogram {Y : Type} (A : Format Y α) {σ : α → ℝ} (hσ : A.LocalSum σ) (f : Y → X) :
    Scheme (A.map f) σ where
  Label n := Set (Fin n → α)
  sector j := A.sector j
  exchange _ e := Format.sector_eq (fun x => ⟨e, fun _ => A.eqAt_refl x _⟩)
  total h := hσ.sum_eq (by rw [← h]; apply Format.mem_sector_self)
  box := by
    intro n j k hk
    apply Format.sector_eq
    apply A.sector_isBox
    intro y
    obtain ⟨l, hl, e⟩ := hk (f y)
    change A.sector l = A.sector j at hl
    exact ⟨l, by rw [← hl]; apply Format.mem_sector_self, fun i => e i y rfl⟩

/-- Scores by legs. -/
structure Letters (A : Format X α) (ι : Type) where
  place : ι → X
  weight : ι → α → ℝ
  respects (i) (j k : α) : A.eqAt (place i) j k → weight i j = weight i k

namespace Letters

variable {ι : Type} [Fintype ι] {A : Format X α} (S : Letters A ι)

def score (j : α) : ℝ := ∑ i, S.weight i j

theorem localSum : A.LocalSum S.score := by
  suffices ∀ (s : Finset ι), A.LocalSum (fun j => ∑ i ∈ s, S.weight i j) from this _
  classical
  intro s
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i _ h ih =>
    simp only [Finset.sum_insert h]
    exact .add (.site _ (S.respects i)) ih

/-- Example: total score on each powered leg (take extra count zero),
or further refined by any desired additive counts on those legs. -/
def totals {M : Type} [AddCommMonoid M]
    (extra : ι → α → M) (h : ∀ i j k, A.eqAt (S.place i) j k → extra i j = extra i k) :
    Scheme A S.score where
  Label _ := ι → ℝ × M
  sector j i := (∑ m, S.weight i (j m), ∑ m, extra i (j m))
  exchange j e := funext fun i => Prod.ext
    (Equiv.sum_comp e (S.weight i ∘ j)) (Equiv.sum_comp e (extra i ∘ j))
  box := by
    intro n j k hk
    funext i
    obtain ⟨l, hl, e⟩ := hk (S.place i)
    refine Eq.trans ?_ (congrFun hl i)
    exact Prod.mk.injEq .. |>.mpr ⟨(Finset.sum_congr rfl fun m _ => S.respects i _ _ (e m)),
      (Finset.sum_congr rfl fun m _ => h i _ _ (e m))⟩
  total := by
    intro n j k h'
    unfold score
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg Prod.fst (congrFun h' i)

end Letters

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
