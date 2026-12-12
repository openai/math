module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThermalControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SquaredMass

/-! # Adding and perturbing choirs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {X Q R J : Type} [Alphabet Q] [Alphabet R] [Fintype J]

namespace Meter.Laws

variable {A : Arena} [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ}
    (L : Laws m k toll)
include L

variable (u : ℝ) (a : A X)

omit [Fintype J] in
lemma sum_le (p : J → X → Q → ℂ) (s : Finset J) :
    m.fee u a (fun x q => ∑ j ∈ s, p j x q) ≤ ∑ j ∈ s, m.fee u a (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L.zero]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (L.add_le ..).trans (add_le_add le_rfl ih)

lemma plus (z : X → J → ℂ) (w v : Q → J → ℂ) :
    m.fee u a (choir z (w+v)) ≤
      m.fee u a (choir z w) + m.fee u a (choir z v) :=
  le_trans (le_of_eq (congrArg _ (by funext; simp [choir]))) (L.add_le ..)

lemma minus (z : X → J → ℂ) (w v : Q → J → ℂ) :
    m.fee u a (choir z (w-v)) ≤
      m.fee u a (choir z w) + m.fee u a (choir z v) := by
  rw [← L.neg _ _ (choir z v)]
  exact le_trans (le_of_eq (congrArg _ (by funext; simp [choir, sub_eq_add_neg]))) (L.add_le ..)

lemma overlay (z y : X → J → ℂ) (w : Q → J → ℂ) :
    m.fee u a (choir (z+y) w) ≤
      m.fee u a (choir z w) + m.fee u a (choir y w) :=
  le_trans (le_of_eq (congrArg _ (by funext; simp [choir]))) (L.add_le ..)

lemma port (z : X → J → ℂ) (w : Q → J → ℂ) (e : R ≃ Q) :
    m.fee u a (choir z (w ∘ e)) = m.fee u a (choir z w) :=
  L.perm _ _ e (choir z w)

lemma deck₁ (z : X → J → ℂ) (w : Q → J → ℂ) :
    m.fee u a (choir z (fun q : Q × R => w q.1)) = m.fee u a (choir z w) :=
  L.larger _ _ _ (choir z w)

lemma deck₂ (z : X → J → ℂ) (w : Q → J → ℂ) :
    m.fee u a (choir z (fun q : R × Q => w q.2)) = m.fee u a (choir z w) :=
  (L.port u a z (fun q : Q × R => w q.1) (Equiv.prodComm ..)).trans (L.deck₁ u a z w)

lemma muted (t : Therm) (J : Type) [Fintype J] (d : ℝ) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {X Q S : Type} [Alphabet X] [Alphabet Q] {g : X → S} {a : A X}
      {z : X → J → ℂ} {w : Q → J → ℂ},
    Lit t g a → (∀ j, EvenList (fun q => w q j)) →
    ((∀ x j, ‖z x j‖ ≤ δ) ∧ (∀ q j, ‖w q j‖ ≤ d) ∨
     (∀ x j, ‖z x j‖ ≤ d) ∧ (∀ q j, ‖w q j‖ ≤ δ)) →
    m.fee t.u a (choir z w) ≤ 1 := by
  let ε : ℝ := 1 / (1 + Fintype.card J)
  obtain ⟨δ,hδ,hs⟩ := L.tame t.le d (by unfold ε; positivity : 0 < ε)
  refine ⟨δ, hδ, ?_⟩
  intro X Q S _ _ g a z w ha sym bd
  apply (L.sum_le _ _ (fun j => tone (fun x => z x j) (fun q => w q j))
    Finset.univ).trans
  refine (Finset.sum_le_sum (g := fun _ => ε) ?_).trans ?_
  · intro j _
    apply L.shine ha
    intro Z f _
    rcases bd with h|h
    · exact hs f (sym j) (fun q => h.2 q j) (fun x => h.1 x j)
    have rw1 : tone (fun x => z x j) (fun q => w q j) =
        tone (fun x => z x j * δ / d) (fun q => w q j * d / δ) := by
      have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
      funext x q
      rw [tone, tone]; field_simp
    rw [rw1]
    apply hs
    · obtain ⟨e,p⟩ := sym j
      exact ⟨e, by simp [p, neg_div]⟩
    · intro q
      simp [abs_of_pos hd, abs_of_pos hδ, div_le_iff₀ hδ]
      nlinarith [h.2 q j]
    · intro x
      simp [abs_of_pos hd, abs_of_pos hδ, div_le_iff₀ hd]
      nlinarith [h.1 x j]
  · simp only [ε, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    linarith

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
