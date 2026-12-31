module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Redeem
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Route

/-!
# Manifest: fields for building archives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

def Manifest : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (c : Core p), c.rep.FinitelyRamified →
    ∃ K₀ bad, ∀ᶠ m : ℕ in atTop, ∃ K, Dock p K₀ bad m K ∧
      ∀ b ≤ m^2, c.OfKey K₀ K b

namespace Core

variable {p : ℕ} [Fact p.Prime] (c : Core p)
  [NormedAlgebra ℚ_[p] c.K] [EN.Env]

theorem accepts (manifest : Manifest) (channel : Channel) (C : Crate p c.K)
    (hf : c.rep.FinitelyRamified) :
    c.Accepts Library (c.house C) := by
  obtain ⟨d⟩ := c.clear
  obtain ⟨K₀, bad, dock⟩ := manifest c hf
  obtain ⟨L,D,hD,claim⟩ := channel p K₀ bad
  refine ⟨D,hD,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,has⟩ := claim ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop d.d, dock, has] with m hm md mh s hs hb hd r
  subst m
  obtain ⟨K,dock,key⟩ := md
  exact c.redeem C (mh K dock) d hb (by omega) (key _ hb) r

end Core

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
