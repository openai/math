module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Slate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe

/-!
# Capture for a full slate

Choose a single shot capable of simulating all requested kite and probe families,
even though we need them all along sequences of realizations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic Filter

variable [EN.Env] {p : ℕ} [Fact p.Prime] {G Ω : Type} [Finite Ω] [Nonempty Ω]
  (ρ : Gp p → G) (r : Slate G (Probe Ω (p := p)))

structure Capture (s : Shot r.q) : Prop where
  active : s.Has (ρ ∘ r.q.gt)
  probe (k) (hk : k ∈ r.keys) :
    ∀ᶠ x in r.q.ν.ae, k.Same (r.N * r.w) (s.x (s.part x)).val x.val

theorem capture [Finite G]
    (finiteKey : ∀ k ∈ r.keys, ∃ (Y : Type) (_ : Finite Y) (f : r.q.U → Y),
      ∀ x y, f x = f y → k.Same (r.N * r.w) x.val y.val) :
    ∃ s, Capture ρ r s := by
  choose Y _ f hf using fun k : r.keys => finiteKey k k.property
  let g (x : r.q.U) := (ρ (r.q.gt x), fun k => f k x)
  obtain ⟨s, hs⟩ := Shot.exists_has (f := g) (Set.toFinite _)
  refine ⟨s, hs.mono (fun _ _ h => congrArg Prod.fst h), ?_⟩
  intro k hk
  exact Eventually.mono hs fun x h => hf ⟨k,hk⟩ _ _ (congrFun (congrArg Prod.snd h) _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
