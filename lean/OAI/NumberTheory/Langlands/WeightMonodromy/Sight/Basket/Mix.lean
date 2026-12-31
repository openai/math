module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Basket
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Cabinet.Limit.Vault

/-!
# Basket on an ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

namespace Basket

open Voyage

variable {I J Ω Ξ : Type} {n : I → ℝ} {U : UFrame J} {k : J → ℝ}
  {Z : J → AR.Ladder n (Ω × Ξ)}
  {x : ∀ i, ((Z i).R 0).C}
  {W : AR.Ladder n (Ω × Ξ)} {y : (W.R 0).C} {v : I}
  [EN.Env] [Finite Ω] [Nonempty Ω]
  {p : ℕ} [Fact p.Prime] {δ : ℝ}
  (t : AR.TraceLadder U k Z x W y)
  (bs : ∀ i, Basket (Z i) (x i) v p δ)

/-- Mail transfer criterion from the trace. -/
def Mix (b : Basket W y v p δ) : Prop :=
  ∀ {G : Type} {r : Slate G (Probe Ω (p := p))} {s : Shot r.q}
    (Fs : ∀ i, CellFlow ((Z i).step 0) v (x i) r s),
    (∀ i, (bs i).cell.Mail (bs i).cab.bank r s (Fs i)) →
    b.Carries r s (Joins t (.all Fs U))

theorem mix [U.CI] [CabinetAPI] : ∃ b, Mix t bs b := by
  obtain ⟨cab,⟨l⟩⟩ := CabinetAPI.limit U (fun i => (bs i).cab)
  obtain ⟨cell,hc⟩ := afloat t l.rig (.all (fun i => (bs i).cell) U)
  refine ⟨⟨cab,cell⟩, ?_⟩
  intro G r s Fs h
  obtain ⟨F,hF⟩ := join t (.all Fs U)
  exact ⟨F,hc.mail hF (fun k x w _ a ht => l.key k x w ht a)
    (.of_forall fun i _ _ => h i), hF⟩

end Basket
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
