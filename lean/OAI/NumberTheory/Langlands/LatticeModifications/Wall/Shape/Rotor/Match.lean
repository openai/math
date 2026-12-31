module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Revolution

/-!
# Matching through a rotation

We call a rotor *mild* when each panel has lap 0 or 1. In particular
this includes last-to-first rotations. A `Match` requires that
input polynomials transform as expected, and precision does not
increase faster than lap scaling. No other data needs to match
for the basic geometry.

This file includes the nudge calculation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} (r : S.Rotor)
  {A : Ordnance S} {B : Ordnance r.dst}
  {L : R.Alg}

def Mild : Prop := ∀ i, r.lap i = 0 ∨ r.lap i = 1

structure Match (A : Ordnance S) (B : Ordnance r.dst) : Prop where
  mild : r.Mild
  q (i) : B.T.q (r.panel i) = A.T.q i ^ (r.scale i : ℕ)
  prec (i n) : A.N i = some n → ∃ m, B.N (r.panel i) = some m ∧ m ≤ r.scale i * n

lemma match_turn (h : r.Mild) (A : Ordnance S) : r.Match A (r.turn A) :=
  ⟨h, r.turn_q A, fun i n e => ⟨_, by rw [turn_n, e]; rfl, le_refl _⟩⟩

lemma mild_last (h : ∀ i, r.Last i) : r.Mild
  | ⟨i, .inl j⟩ => ((h i).2 j).imp And.right fun e => e.2.2
  | ⟨_, .inr _⟩ => .inl rfl

lemma input_pow_lap (q : S.inputs L) (i) :
    r.input.app q (r.panel i) = (R.tau L ^ r.lap i) (q i) := by
  rcases i with ⟨i,j|j⟩
  · exact (r.wheel i).cut_leg (R.tau L) (fun k => q ⟨i,k⟩) j
  · rw [lap, zpow_zero]; rfl

variable {r}

set_option backward.isDefEq.respectTransparency.types false in
lemma Mild.scale_cases (h : r.Mild) (i) :
    (r.lap i = 0 ∧ (r.scale i : ℕ) = 1) ∨ (r.lap i = 1 ∧ (r.scale i : ℕ) = R.p) := by
  rcases h i with e | e <;> simp [scale,e]

lemma Mild.input_pow (h : r.Mild) (q : S.inputs L) (i) :
    r.input.app q (r.panel i) = q i ^ (r.scale i : ℕ) := by
  rw [input_pow_lap]
  rcases h.scale_cases i with ⟨e,d⟩ | ⟨e,d⟩
  · rw [e,d,pow_one,zpow_zero]; rfl
  · rw [e,d,zpow_one]; rfl

lemma Match.eval (h : r.Match A B) {C : Type} [CommSemiring C] [Algebra R.k C]
    (t : C) (i) :
    B.T.eval t (r.panel i) = A.T.eval t i ^ (r.scale i : ℕ) := by
  rw [Trait.eval, h.q, map_pow]; rfl

lemma Match.input (h : r.Match A B) (t : R.Coord L) :
    r.input.app (A.T.input.app t) = B.T.input.app t := by
  funext j
  obtain ⟨i,rfl⟩ := r.panel.surjective j
  rw [h.mild.input_pow]
  exact (h.eval t i).symm

private lemma relaxed_dvd {a b : ℕ+} (e : a ≤ b) (t : R.Coord L) (n) :
    R.relaxed n t (some a) ∣ R.relaxed n t (some b) :=
  pow_dvd_pow _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ e) 1)

set_option backward.isDefEq.respectTransparency.types false in
private lemma relaxed_pow (a : ℕ+) (t : R.Coord L) (n) :
    R.relaxed (n+1) t (some a) ^ R.p =
      R.relaxed n t (some (⟨R.p,(Fact.out : R.p.Prime).pos⟩ * a)) := by
  rw [Ground.relaxed, Ground.relaxed, pow_right_comm, R.margin_succ]
  simp only [pow_succ, PNat.mul_coe, mul_assoc]; rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma relaxed_shift (h : r.Match A B) (i) (t : R.Coord L)
    (n m : ℕ) (big : n+1 ≤ m) :
    R.relaxed n t (B.N (r.panel i)) ∣ R.relaxed m t (A.N i) ^ (r.scale i : ℕ) := by
  induction m, big using Nat.le_induction with
  | succ m hm ih =>
    rw [← R.relaxed_mul_loss, mul_pow]
    exact dvd_mul_of_dvd_left ih _
  | base =>
    cases e : A.N i with
    | none => simp [Ground.relaxed, (r.scale i).pos.ne']
    | some a =>
      obtain ⟨b,eb,le⟩ := h.prec _ _ e
      rw [eb]
      apply (relaxed_dvd le t n).trans
      rcases h.mild i with l | l
      · simp only [scale, l, Int.toNat_zero, pow_zero, one_mul, PNat.one_coe, pow_one]
        exact ⟨_,(R.relaxed_mul_loss ..).symm⟩
      · simp [scale, l, relaxed_pow]

lemma Mild.add_pow (h : r.Mild) {C : Type} [CommRing C] [ZeroCast C R.p]
    (i) (x y : C) :
    (x+y) ^ (r.scale i : ℕ) = x ^ (r.scale i : ℕ) + y ^ (r.scale i : ℕ) := by
  rcases h.scale_cases i with ⟨_,e⟩ | ⟨_,e⟩
  · simp [e]
  · rw [e]
    exact map_add (pfrob C R.p) _ _

lemma Match.nudge (h : r.Match A B) (t : R.Coord L)
    (n m : ℕ) (big : n+1 ≤ m) (e : S.inputs L) :
    ∃ v, r.input.app (A.T.nudge A.N m t e) = B.T.nudge B.N n t v := by
  suffices ∀ j, ∃ y, r.input.app (A.T.nudge A.N m t e) j =
      B.T.input.app t j + R.relaxed n t (B.N j) * y from
    ⟨fun j => (this j).choose, funext fun j => (this j).choose_spec⟩
  intro j
  obtain ⟨i,rfl⟩ := r.panel.surjective j
  obtain ⟨z,ez⟩ := relaxed_shift h i t n m big
  rw [h.mild.input_pow, Trait.nudge, h.mild.add_pow, mul_pow,
    ← h.input, h.mild.input_pow, ez, mul_assoc]
  exact ⟨_,rfl⟩

lemma Match.offset (h : r.Match A B) {C : Type} [CommRing C] [Algebra R.k C]
    [ZeroCast C R.p] (t : C) (e : S.Panel → C) :
    ∃ v, ∀ i, B.T.offset B.N t v (r.panel i) =
      (A.T.offset A.N t e i) ^ (r.scale i : ℕ) := by
  have div (i) :
      Precision.power t (B.N (r.panel i)) ∣ Precision.power t (A.N i) ^ (r.scale i : ℕ) := by
    cases eq : A.N i with
    | none => simp [Precision.power, (r.scale i).pos.ne']
    | some a =>
      obtain ⟨b,eb,le⟩ := h.prec _ _ eq
      rw [eb,Precision.power,Precision.power,← pow_mul,mul_comm]
      exact pow_dvd_pow _ le
  choose z hz using div
  let q i := z i * e i ^ (r.scale i : ℕ)
  refine ⟨q ∘ r.panel.symm, fun i => ?_⟩
  rw [Trait.offset,Function.comp_apply,r.panel.symm_apply_apply,
    h.eval,Trait.offset,h.mild.add_pow,mul_pow,hz,mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
