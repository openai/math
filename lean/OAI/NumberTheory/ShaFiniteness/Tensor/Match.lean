module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Test
public import OAI.NumberTheory.ShaFiniteness.Tensor.Compare
public import OAI.NumberTheory.ShaFiniteness.Tensor.Optimal

/-!
# Lexicographic tests and transfer through a prefix

We can propagate equality along a comparison as soon as we know
nonnegativity of the surplus for each atom in the prefix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

open Test

def score (s : Site w B) : ℕ → ℝ :=
  Function.extend code (result s (.refl _)) (fun _ => 0)

lemma score_code (s : Site w B) (x : Test V) :
    score s x.code = x.result s (.refl _) :=
  code_injective.extend_apply ..

lemma score_default (s : Site w B) {n} (hn : n ∉ Set.range (code (V := V))) :
    score s n = 0 :=
  Function.extend_apply' _ _ _ hn

lemma score_transfer {v} {t : Site w B} (f : Transfer ultra v t) (n) :
    Tendsto (fun i => score (v i) n) ultra (𝓝 (score t n)) := by
  by_cases h : n ∈ Set.range (code (V := V))
  · obtain ⟨x, rfl⟩ := h
    simp only [score_code]
    exact result_transfer f _ x
  · simp only [score_default _ h]
    exact tendsto_const_nhds

variable {s : Site w B} {t : Bool → Site w B} {l : s.X} {H : s.L}
variable (f : Comparison s t l H) (e : ℕ ↪ ℕ)

/-- Matching of scores and lengths, and intertwining evaluations,
in each individual output of the comparison. -/
structure Match (x : Test V) : Prop where
  res (i) : x.result (t i) (.refl _) = x.result s e
  trace (i) : len (x.eval (t i) (.refl _)) = len (x.eval s e)
  map (i) : f.g i (x.eval s e) = x.eval (t i) (.refl _)

private lemma match_normal (x : Test V)
    (trace : ∀ (u : Site w B) d, x.result u d = len (x.eval u d))
    (max : ∀ i, x.result (t i) (.refl _) ≤ x.result s e)
    (le : ∀ i, f.g i (x.eval s e) ≤ x.eval (t i) (.refl _)) : Match f e x := by
  simp only [trace] at max
  have h := f.match_len le max
  exact ⟨fun i => by rw [trace, trace, (h i).1], fun i => (h i).1, fun i => (h i).2⟩

variable (down : ∀ i, Before (score (t i)) (score s))
include down

private lemma max_of_match (x : Test V) (ih : ∀ y : Test V, y.code < x.code → Match f e y)
    (i) : x.result (t i) (.refl _) ≤ x.result s e := by
  rw [← x.result_rename s e, ← score_code, ← score_code]
  refine down i x.code fun k hk => ?_
  by_cases h : k ∈ Set.range (code (V := V))
  · obtain ⟨y, rfl⟩ := h
    rw [score_code, score_code, (ih y hk).res, y.result_rename s e]
  · rw [score_default _ h, score_default _ h]

lemma match_test (x : Test V)
    (nn : ∀ q, (atom q).code ≤ x.code → 0 ≤ f.surplus e (question q)) :
    Match f e x := by
  induction x using (measure (code (V := V))).wf.induction with
  | h x ih =>
    have previous (y : Test V) (hy : y.code < x.code) : Match f e y :=
      ih y hy (fun q hq => nn q (hq.trans hy.le))
    clear ih
    have max := max_of_match f e down x previous
    cases x with
    | atom q =>
      simp only [result, eval_atom] at max
      simp only [eval] at max
      have h := f.match_atom max (nn q le_rfl)
      constructor
      · intro i
        simp only [result, eval_atom]
        rw [eval]
        exact (h i).1
      · simp [eval, Site.len_atom]
      · intro i
        rw [eval_atom, eval]
        exact (h i).2
    | zero =>
      apply match_normal f e _ (fun _ _ => rfl) max
      simp [eval, f.zero]
    | lift x a =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, f.g_shift, (previous x (lt_code_lift x a)).map]
    | stretch x a =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, f.g_dil, (previous x (lt_code_stretch x a)).map]
    | meet x y =>
      apply match_normal f e _ (fun _ _ => rfl) max
      intro i
      rw [eval, eval, ← (previous x (lt_code_meet₁ x y)).map, ← (previous y (lt_code_meet₂ x y)).map]
      exact (f.mono i).map_inf_le ..
    | join x y =>
      simp only [result, neg_le_neg_iff] at max
      have le (i) : (join x y).eval (t i) (.refl _) ≤ f.g i ((join x y).eval s e) := by
        rw [eval, eval, ← (previous x (lt_code_join₁ x y)).map, ← (previous y (lt_code_join₂ x y)).map]
        exact (f.mono i).le_map_sup ..
      have h := f.match_neg le max
      exact ⟨fun i => congrArg Neg.neg (h i).1, fun i => (h i).1, fun i => (h i).2⟩

/-- A prefix of successful comparisons gives maximality of the energy
at a new atom, regardless of the sign of the surplus there. -/
lemma energy_bound (q : Query V)
    (nn : ∀ r, (atom r).code < (atom q).code → 0 ≤ f.surplus e (question r)) :
    f.avgEnergy (question q) ≤ size (s.atom (readdr e (question q))) ^ 2 := by
  have max := max_of_match f e down (atom q) (fun y hy =>
    match_test f e down y (fun r hr => nn r (hr.trans_lt hy)))
  simp only [result, eval_atom] at max
  simp only [eval] at max
  exact f.avgEnergy_le max

lemma conditional_test (nn : ∀ q, 0 ≤ f.surplus e (question q)) (x : Test V) :
    pair (indic H) (x.eval s e) = len H * len (x.eval s e) := by
  have h := match_test f e down x (fun q _ => nn q)
  rw [f.conditional, h.map, h.trace]

end OAI.NumberTheory.ShaFiniteness.Tensor
