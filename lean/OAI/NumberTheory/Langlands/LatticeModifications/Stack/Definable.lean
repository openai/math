module

public import OAI.NumberTheory.Langlands.UFrame.Saturation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Uniformizing pointwise choices

Countably many internal conditions imply choices can be made as a deterministic
function of *that index and its data only*, via U-frame saturation. Used to
select representatives not depending on a choice of positive mean statistic.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Filter

variable {I E : Type*} (U : UFrame I) {X : I → E → Type*}

def Definable (P : (e : I → E) → (∀ i, X i (e i)) → Prop) : Prop :=
  ∃ p : ℕ → (i : I) → (e : E) → X i e → Prop,
    ∀ e x, P e x ↔ ∀ n, ∀ᶠ i in U.f, p n i (e i) (x i)

namespace Definable

variable {U} {P Q : (e : I → E) → (∀ i, X i (e i)) → Prop}

lemma cong (h : Definable U P) (e : ∀ e x, P e x ↔ Q e x) : Definable U Q :=
  (show P = Q from funext fun f => funext fun x => propext (e f x)) ▸ h

lemma internal (p : ∀ i e, X i e → Prop) :
    Definable U (fun e x => ∀ᶠ i in U.f, p i (e i) (x i)) :=
  ⟨fun _ => p, fun _ _ => (forall_const _).symm⟩

lemma and (h : Definable U P) (k : Definable U Q) :
    Definable U (fun e x => P e x ∧ Q e x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,k⟩ := k
  exact ⟨fun n i e x => p n i e x ∧ q n i e x, by simp [h,k,eventually_and,forall_and]⟩

lemma allNat {p : ℕ → (e : I → E) → (∀ i, X i (e i)) → Prop}
    (h : ∀ n, Definable U (p n)) : Definable U (fun e x => ∀ n, p n e x) := by
  choose q h using h
  refine ⟨fun n => q n.unpair.1 n.unpair.2, fun e x => ⟨?_,?_⟩⟩
  · exact fun he n => (h _ _ _).mp (he _) _
  · intro he n
    exact (h _ _ _).mpr fun k => by simpa using he (Nat.pair n k)

lemma select [U.CI] [Nonempty E] [∀ i e, Nonempty (X i e)]
    (h : Definable U P) (allP : ∀ e, ∃ x, P e x) :
    ∃ x : ∀ i e, X i e, ∀ e, P e (fun i => x i (e i)) := by
  obtain ⟨p,h⟩ := h
  have ⟨x,hx⟩ := U.saturation (P := fun i n (x : ∀ e, X i e) => ∀ e, p n i e (x e)) ?_
  · exact ⟨x, fun e => (h _ _).mpr fun n => (hx n).mono fun _ hi => hi _⟩
  · intro s
    have : ∀ᶠ i in U.f, ∀ e, ∃ x, ∀ n ∈ s, p n i e x := by
      apply U.eventually_forall.mpr
      intro e
      obtain ⟨x,hx⟩ := allP e
      exact U.eventually_exists.mpr ⟨x, (eventually_all_finset s).mpr fun n _ => (h _ _).mp hx n⟩
    filter_upwards [this] with i hi
    choose x hx using hi
    exact ⟨x, fun n hn e => hx e n hn⟩

lemma allPos {p : ℝ → (e : I → E) → (∀ i, X i (e i)) → Prop}
    (h : ∀ ε > 0, Definable U (p ε))
    (mono : ∀ a > 0, ∀ b ≥ a, ∀ e x, p a e x → p b e x) :
    Definable U (fun e x => ∀ ε > 0, p ε e x) := by
  refine (allNat (p := fun n => p (1 / (n + 1))) fun _ => h _ ?_).cong ?_
  · positivity
  intro e x
  refine ⟨fun hx ε hε => ?_, fun hx n => hx _ ?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    exact mono _ (by positivity)
      _ hn.le _ _ (hx n)
  · positivity

end Definable

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
