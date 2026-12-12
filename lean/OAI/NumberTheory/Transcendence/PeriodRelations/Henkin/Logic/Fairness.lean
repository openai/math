module

public import OAI.NumberTheory.Transcendence.Eff.Finite
public import OAI.NumberTheory.Transcendence.Eff.MoreTools
import OAI.NumberTheory.Transcendence.Eff.GaloisLift

/-!
# Fair chains

Scheduling, also effectively for r.e. local obligations that can
always be met at good states. No decidability (nor even enumerability)
of the "good" predicate is needed.

We don't use a `Preorder` instance to be flexible about the order
(e.g. list inclusion).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Henkin.Logic.Fair

open Effective

universe u v
variable {A : Type u} {B : Type v}

/-- Chain of states, eventually responding to every obligation that
arose at some stage. -/
structure Chain (le : A → A → Prop) (good : A → Prop)
    (demand accept : A → B → Prop) (f : ℕ → A) : Prop where
  mono : ∀ i j, i ≤ j → le (f i) (f j)
  valid : ∀ i, good (f i)
  met : ∀ i b, demand (f i) b → ∃ j, accept (f j) b

section Internal

variable (le : A → A → Prop) (good : A → Prop)
    (demand accept : A → B → Prop)

/-- Common assumptions on order and demands. -/
structure Mono : Prop where
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  move : ∀ x y b, le x y → demand x b → demand y b

variable {K : Type*} (π : K → A)

/-- On K-codes of states, a plan for fair scheduling: given old code i
and later code k, each n gives a next code. Must really satisfy the
n-th obligation of i when the pair is valid. -/
private structure Plan (N : K → K → ℕ → K) : Prop where
  extend : ∀ i k n, le (π i) (π k) → good (π k) →
    le (π k) (π (N i k n)) ∧ good (π (N i k n))
  cover : ∀ i b, demand (π i) b → ∃ n, ∀ k, le (π i) (π k) → good (π k) →
    accept (π (N i k n)) b

private def sequence (N : K → K → ℕ → K) (k : K) : ℕ → K
  | 0 => k
  | n+1 => N (sequence N k n.unpair.1) (sequence N k n) n.unpair.2
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.unpair_left_le _)
  · exact Nat.lt_succ_self _

private theorem chain_of_plan (h : Mono le demand) (N : K → K → ℕ → K)
    (p : Plan le good demand accept π N) (z : K) (hz : good (π z)) :
    Chain le good demand accept (fun n => π (sequence N z n)) := by
  let f := sequence N z
  have recn n : f (n+1) = N (f n.unpair.1) (f n) n.unpair.2 := by unfold f; rw [sequence]
  have hchain (n : ℕ) :
      good (π (f n)) ∧ ∀ i, i ≤ n → le (π (f i)) (π (f n)) := by
    induction n with
    | zero =>
      constructor
      · simpa only [f, sequence]
      · intro i e
        rw [Nat.eq_zero_of_le_zero e]
        exact h.refl _
    | succ n ih =>
      have step : le (π (f n)) (π (f (n+1))) ∧ good (π (f (n+1))) := by
        rw [recn]
        exact p.extend _ _ _ (ih.2 _ (Nat.unpair_left_le _)) ih.1
      refine ⟨step.2, ?_⟩
      intro i e
      rcases e.eq_or_lt with e|e
      · rw [e]
        exact h.refl _
      · exact h.trans _ _ _ (ih.2 _ (Nat.le_of_lt_succ e)) step.1
  refine ⟨fun i j e => (hchain j).2 i e, fun n => (hchain n).1, ?_⟩
  intro i b d
  obtain ⟨n, hn⟩ := p.cover (f i) b d
  use Nat.pair i n + 1
  rw [sequence, Nat.unpair_pair]
  exact hn _ ((hchain _).2 _ (Nat.left_le_pair _ _)) (hchain _).1

/-- Ordinary fair scheduling. -/
theorem exists_chain [Countable B] (h : Mono le demand)
    (x₀ : A) (hx : good x₀)
    (step : ∀ x b, good x → demand x b →
      ∃ y, le x y ∧ good y ∧ accept y b) :
    ∃ f, Chain le good demand accept f := by
  classical
  obtain ⟨index, inject⟩ := Countable.exists_injective_nat B
  have hstep (x : A) (n : ℕ) : ∃ y, good x →
      le x y ∧ good y ∧ ∀ b, index b = n → demand x b → accept y b := by
    by_cases e : good x ∧ ∃ b, index b = n ∧ demand x b
    · obtain ⟨g, b, rfl, d⟩ := e
      obtain ⟨y, l, v, a⟩ := step x b g d
      exact ⟨y, fun _ => ⟨l, v, fun b' e' _ => (inject e').symm ▸ a⟩⟩
    · exact ⟨x, fun g => ⟨h.refl _, g, fun b e' d => (e ⟨g,b,e',d⟩).elim⟩⟩
  choose N hN using hstep
  refine ⟨_, chain_of_plan le good demand accept id h (fun _ => N) ?_ x₀ hx⟩
  constructor
  · exact fun _ x n _ g => ⟨(hN x n g).1, (hN x n g).2.1⟩
  · intro i b d
    exact ⟨index b, fun x l g => (hN x _ g).2.2 b rfl (h.move i x b l d)⟩

end Internal

private theorem indexable_subtype :
    Can (ALL (A : Type u) [ERep A] (p : A → Prop),
      indexable A ⟶ₑ indexable (Subtype p)) := by
  eff_intro A _ p t
  eff_obtain i (e) := t
  eff_use fun x => i x.val
  eff_split
  · eff
  · eff_intro x h
    eff_change getE x.val
    eff_apply e eff_snd x.val
    eff_apply h

/-- Partial function uniformization on an indexable input.
Extend arbitrarily outside the domain. -/
private theorem uniform :
    Can (ALL (A : Type u) [ERep A] (p : A → Prop) (q : A → ℕ → Prop),
      indexable A ⟶ₑ
      (INPUT x, ALL _ : p x, FIND n, q x n) ⟶ₑ
      SOME f : A → ℕ, ensureE (∀ x, p x → q x (f x)) (INPUT x, ALL _ : p x, getE (f x))) := by
  classical
  eff_intro A _ p q _ step
  eff_obtain g hg := can_choose_find (Subtype p) (fun _ => ℕ) (fun x n => q x n)
  · eff [indexable_subtype]
  · eff_intro x
    eff_apply step x.val x.prop
    eff
  eff_use fun x => if h : p x then g ⟨x,h⟩ else 0
  eff_split
  · eff_intro x hx
    rw [dite_eq_left hx]
    eff
  · intro x hx
    simpa only [dite_eq_left hx] using hg ⟨x,hx⟩

private def runPlan (le : A → A → Prop) (good : A → Prop)
    (π : ℕ → A) (N : ℕ → ℕ → ℕ → ℕ) : ETask :=
  INPUT i k n, ALL _ : le (π i) (π k) ∧ good (π k), getE (N i k n)

private theorem iterate :
    Can (ALL (A : Type u) (B : Type v) [ERep A]
        (le : A → A → Prop) (good : A → Prop) (demand accept : A → B → Prop) (_ : Mono le demand),
      INPUT (π : ℕ → A) (z : ℕ),
      ALL (_ : good (π z)) (N : ℕ → ℕ → ℕ → ℕ) (_ : Plan le good demand accept π N),
        runPlan le good π N ⟶ₑ FIND f, Chain le good demand accept f) := by
  eff_intro A B _ le good demand accept h π z hz N p run
  have chain := chain_of_plan _ _ _ _ _ h N p z hz
  eff_have : getE (sequence N z)
  · eff_rec ih on n => n
    eff_destruct! n with [] [n]
    · rw [sequence]; eff
    rw [sequence]
    eff_apply run _ _ _ ⟨chain.mono _ _ (Nat.unpair_left_le _), chain.valid n⟩
    · eff_apply ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le n))
      eff
    · eff_apply ih _ (Nat.lt_succ_self n)
      eff
    · eff
  eff_use fun n => π (sequence N z n)
  · eff
  · exact chain

/-- Effective fair scheduling. -/
theorem effective :
    Can (ALL (A : Type u) (B : Type v) [ERep A] [ERep B]
        (le : A → A → Prop) (good : A → Prop)
        (demand accept : A → B → Prop) (_ : Mono le demand),
      enumerate A ⟶ₑ semiEqE A ⟶ₑ semiEqE B ⟶ₑ
      (INPUT x, enumerate (Subtype (demand x))) ⟶ₑ
      (INPUT x b, ALL (_ : good x) (_ : demand x b),
        FIND y, le x y ∧ good y ∧ accept y b) ⟶ₑ
      INPUT x₀, ALL _ : good x₀, FIND f, Chain le good demand accept f) := by
  eff_intro A B _ _ le good demand accept h _ _ _ demands step x₀ hx
  let : Nonempty A := ⟨x₀⟩
  -- Code all states by natural numbers.
  eff_obtain π surj := can_surj_nat A
  · eff
  · eff
  eff_have code : INPUT x : A, FIND k, π k = x
  · eff_intro x
    eff_apply can_search ℕ _ (surj x)
    · eff
    · eff
  eff_obtain z hz := code x₀
  · eff
  -- Fix enumerations of the obligations at each code.
  let Goal (i : ℕ) := Option (Subtype (demand (π i)))
  eff_obtain q hq := can_choose_find ℕ (fun i => ℕ → Goal i)
    (fun _ => Function.Surjective)
  · eff
  · eff_intro i
    eff_apply can_surj_nat (Goal i)
    · unfold Goal; eff
    · unfold Goal; eff
  -- Transition at a triple of codes. Use uniformization to have
  -- fixed choices, albeit only being able to run at valid triples.
  eff_obtain t ht (run) := uniform (ℕ × ℕ × ℕ)
    (fun s => le (π s.1) (π s.2.1) ∧ good (π s.2.1))
    (fun s j => (le (π s.2.1) (π j) ∧ good (π j)) ∧
      ∀ b, q s.1 s.2.2 = some b → accept (π j) b.val)
  · eff
  · eff_intro s hs
    eff_destruct! eq : q s.1 s.2.2 with [] [b]
    · eff_use s.2.1
      · eff
      · exact ⟨⟨h.refl _, hs.2⟩, by simp [eq]⟩
    · eff_obtain y hy := step (π s.2.1) b.val hs.2 (h.move _ _ _ hs.1 b.prop)
      · eff
      · eff
      eff_obtain j hj := code y
      · eff
      eff_use j
      · eff
      · subst y
        exact ⟨⟨hy.1, hy.2.1⟩, fun b' eq' => Option.some.inj (eq.symm.trans eq') ▸ hy.2.2⟩
  let N (i k n : ℕ) := t (i,k,n)
  have plan : Plan le good demand accept π N := by
    constructor
    · exact fun i k n l g => (ht (i,k,n) ⟨l,g⟩).1
    intro i b d
    obtain ⟨n,e⟩ := hq i (some ⟨b,d⟩)
    exact ⟨n, fun k l g => (ht (i,k,n) ⟨l,g⟩).2 _ e⟩

  eff_apply iterate A B le good demand accept h π z (hz.symm ▸ hx) N plan
  · eff
  · eff
  · eff_intro i k n d
    eff_apply run (i,k,n) d
    eff
