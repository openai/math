module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Footing
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Source

/-!
# Two boundaries for packet production

* Reel theorem: for any request, a press and good packets at a sequence
  of widths tending to infinity.
* Engine theorem: turn *any* such sequence into a package.
  The package comes with traces through to the given packets and
  control of the emit ranges at the places without horizontal address.
  (This is for carrying Jensen payloads.)

This split allows the Reel theorem and thus the package target to
be proved without using the Jensen machinery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Filter
open scoped Ac

variable {K P : GField} {r : Request K P} {Ω : Type}

structure Reel (r : Request K P) (Ω : Type) where
  I : Type
  U : UFrame I
  S : Press r
  D : I → ℝ
  A (i) : Source S Ω (D i)

namespace Reel

variable (g : Reel r Ω)

structure Ready (L : Panel.Law Ω) (c : ℝ) : Prop where
  ci : g.U.CI
  law : g.S.Law
  price : g.S.Price c
  good (i) : (g.A i).Good L
  tendsto : Tendsto g.D g.U.f atTop

variable {C : ℝ} {L : Panel.Law Ω} (B : Package r C L)

abbrev roots (i : g.I) : Foot K P Ω where
  ladder := (g.A i).ladder
  X := (g.A i).X
  pad := (g.A i).pad

abbrev NodeLink (x : r.A → ℝ) := Footing g.U g.roots B x

structure Link : Prop where
  dye (x) : ∀ᶠ i in g.U.f, (g.A i).Dye x
  node (x) (hx : 0 ≤ width x) : Nonempty (g.NodeLink B x)

end Reel

def ReelTheorem : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ {K P : GField} (r : Request K P), r.Valid →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate →
        ∃ (L : Panel.Law Ω) (g : Reel r Ω), L.rate = rate ∧ g.Ready L c

def EngineTheorem : Prop :=
  ∀ c : ℝ, 1 ≤ c →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {K P : GField} {r : Request K P} {Ω : Type} [Finite Ω] [Nonempty Ω]
        {L : Panel.Law Ω} (g : Reel r Ω), g.Ready L c → ∃ B : Package r C L, g.Link B

theorem EngineTheorem.target (engine : EngineTheorem) (reel : ReelTheorem) : Target := by
  obtain ⟨c, hc, build⟩ := reel
  obtain ⟨C, hC, run⟩ := engine c hc
  refine ⟨C, hC, ?_⟩
  intro K P r hr Ω _ _ rate hrate
  obtain ⟨L, g, hL, hg⟩ := build r hr Ω rate hrate
  obtain ⟨B, -⟩ := run g hg
  exact ⟨L, hL, ⟨B⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
