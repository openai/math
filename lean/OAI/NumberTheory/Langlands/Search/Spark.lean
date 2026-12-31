module

public import OAI.NumberTheory.Langlands.Search.Engine
public import OAI.NumberTheory.Langlands.Search.Fuel

/-!
# Pitches via place payments

A spark allows one local payment per place. Combining it with supply (fuel)
on exponential-density windows yields the one-to-many payment laws for the
engine. Labels needn't be finite; here they just restrict the prime law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search
open Real Filter PNT

variable {L S V : Type} [CompleteLattice L] [CompleteLattice S] [Ranked S]
  (H : Score L → Score S) (h : S → EReal)
  (n : V → ℝ) (P : V → ℝ → ℝ → Score L → Score L → Prop)

def Spark : Prop :=
  ∀ (B : Batch V) {err pred},
    B.Pays (fun v α => ∃ f g, P v α err f g ∧ pred f g) →
    canPay H h (B.total n) err pred

variable {H h n P}

namespace Spark

lemma mono (hs : Spark H h n P)
    {P'} (hle : P' ≤ P) : Spark H h n P' := by
  intro B err pred hb
  apply hs
  intro v hv
  obtain ⟨hp, f, g, hP, hfg⟩ := hb v hv
  exact ⟨hp, f, g, hle _ _ _ _ _ hP, hfg⟩

lemma pull (hs : Spark H h n P) {U : Type} (e : U → V) (he : Function.Injective e) :
    Spark H h (fun u => n (e u)) (fun u => P (e u)) := by
  intro B err pred hb
  let C : Batch V := ⟨B.s.map ⟨e,he⟩, Function.extend e B.α 0⟩
  have eq : C.total n = B.total (fun u => n (e u)) := by
    simp only [C, Batch.total, Finset.sum_map, Function.Embedding.coeFn_mk, he.extend_apply]
  rw [← eq]
  apply hs
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  simpa only [C, Function.Embedding.coeFn_mk, he.extend_apply] using hb u hu

lemma pay (hs : Spark H h n P)
    {pred : ℝ → Score L → Score L → Prop} {err d c}
    (hf : Fuel n d (fun X v α => ∃ f g, P v α err f g ∧ pred X f g)) (hc : c < d) :
    ∀ᶠ X in atTop, canPay H h (c * exp X) err (pred X) := by
  filter_upwards [hf.cash hc] with X hx
  obtain ⟨B, hb, ht⟩ := hx
  exact (hs B hb).mono ht le_rfl (fun _ _ => id)

variable {w : ℝ} {f : Score L} {F : ℝ → Score L → Prop}

lemma pitch_fuel (hs : Spark H h n P) (time : V → ℝ)
    (hf : ∀ err > 0, ∀ a b, a ≤ b →
      Fuel n (w * (exp b - exp a)) (fun X v α =>
        time v - X ∈ Set.Ico a b ∧
          ∃ g, F (time v) g ∧ P v α err f g ∧ P v α err g f)) :
    Pitch H h w f F := by
  intro ι fin l r hl hd c hc err he
  have hf' := Fuel.sum (fun i => hf err he _ _ (hl i))
    (fun _ _ _ _ _ _ h₁ h₂ => by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) h₁.1 h₂.1)
  rw [Finset.mul_sum] at hc
  refine (hs.pay (hf'.mono ?_) hc).and (hs.pay (hf'.mono ?_) hc)
  · rintro X v _ ⟨i, hy, g, hg, hp, _⟩
    exact ⟨_, _, hp, rfl, i, _, hy, by rwa [add_sub_cancel]⟩
  · rintro X v _ ⟨i, hy, g, hg, _, hp⟩
    exact ⟨_, _, hp, rfl, i, _, hy, by rwa [add_sub_cancel]⟩

lemma pitch (hs : Spark H h n P)
    {r : Rate} {D : Size V} {A : Set V} {d k : ℝ}
    (hp : HasPrimeLaw r D (A.indicator n) d) (hk : 0 ≤ k) (s : ℝ)
    (hP : ∀ err > 0, ∀ᶠ v in cofinite, v ∈ A →
      ∃ g, F (s + D.L v) g ∧
        P v (k * exp s * D.L v) err f g ∧ P v (k * exp s * D.L v) err g f) :
    Pitch H h (k*d) f F := by
  apply hs.pitch_fuel (fun v => s + D.L v)
  intro err he a b hab
  apply Fuel.primes_all hp (s := s) hk hab
  filter_upwards [hP _ he] with v hv ha X hy
  exact ⟨hy, hv ha⟩

lemma massPitch (hs : Spark H h n P)
    {R : Finset (Score L)} {b}
    (hf : ∀ err > 0, ∀ l r, l ≤ r → r - l ≤ b →
      Fuel n (w * (exp r - exp l)) (fun X v α =>
        ∃ f g, P v α err f g ∧ f ∈ R ∧ ∃ y ∈ Set.Ico l r, F (X+y) g)) :
    MassPitch H h w b R F := by
  intro l r hl hb c hc err he
  exact hs.pay (hf _ he _ _ hl hb) hc

end Spark
end OAI.NumberTheory.Langlands.Search
