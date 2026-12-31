module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Deliver
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Heat
import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Enhanced reels; Sight via packet Engine

Request Jensen payload through the Engine link. Use dye, guaranteed
marker-by-marker; a slate requests only a fixed finite batch.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Dawn Filter Restr Restr.Packet Heat

variable [EN.Env]

variable {K P : GField} {r : Request K P} {Ω Ξ : Type}
   [Finite Ω] [Nonempty Ω]

def Charged (v : FinPlace P) (ρ : Gp v.p → K.G) (δ : ℝ) (g : Reel r (Ω × Ξ)) : Prop :=
  ∀ {L : Panel.Law (Ω × Ξ)} {C : ℝ} (B : Package r C L), g.Link B →
    ∃ Cs : g.I → Cabinet Ω v.p δ,
      Nonempty (Cargo g.U g.roots (fun i => (Cs i).signals) (fun i => (Cs i).bank) v ρ)

variable [DawnAPI] [CabinetAPI] [Win.RoomAPI]

theorem Launchpad.charge
    {S : Press r} {c δ : ℝ} (hc : 1 ≤ c) (hl : S.Law) (hp : S.Price c)
    {v : FinPlace P} {ρ : Gp v.p → K.G}
    (A : Launchpad Ω Ξ S v ρ δ) :
    ∃ g : Reel r (Ω × Ξ), g.Ready (.canonical _ δ) c ∧ Charged v ρ δ g := by
  let D (i : ℕ) : PosReal := ⟨i+1, by positivity⟩
  have dt : Tendsto (fun i => (D i).val) UFrame.omega.f atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left UFrame.omega_le_atTop
  choose R hR hTrail using fun i => DawnAPI.fire hl hp hc (D i).property (A.valid (D i))

  let g : Reel r (Ω × Ξ) := ⟨ℕ, .omega, S, fun i => D i, R⟩
  refine ⟨g, ⟨(inferInstance : UFrame.omega.CI), hl, hp, hR, dt⟩, ?_⟩
  intro L C B link
  choose b hb using fun i => fuel ρ (A.basket (D i)) (hR i) (hTrail i).some
  have dye m : ∀ᶠ i in UFrame.omega.f, Dyed (R i) m := link.dye _
  refine ⟨fun i => (b i).cab, ⟨⟨fun i => (b i).cell,
    fun m => (dye m).mono fun _ h => h.rank.le, ?_⟩⟩⟩
  intro q
  obtain ⟨s, hs⟩ := A.serves q
  have dt' : Tendsto D UFrame.omega.f atTop :=
    tendsto_atTop.2 fun x => dt.eventually (eventually_ge_atTop x.val)
  exact ⟨s, ((dt'.eventually hs).and (q.batch ρ s dye)).mono fun i h => hb i q s h.1 h.2⟩

theorem LaunchTheorem.target [Panel.BookAPI]
    (pad : SparsePadding.{0}) (a : AssemblyThm)
    (engine : EngineTheorem) (launch : LaunchTheorem) :
    Target := by
  obtain ⟨c, hc, launch⟩ := launch
  obtain ⟨C, hC, run⟩ := engine c hc
  refine ⟨C, hC, ?_⟩
  intro K P r hr p _ v hv
  subst p
  intro addr ρ σ hσ hρ Ω _ _ δ hd
  obtain ⟨S, hl, hp, ⟨A⟩⟩ := launch r hr v.val ρ σ hσ hρ δ hd Ω (Book.Pad Ω)

  obtain ⟨g, hg, charged⟩ := A.charge hc hl hp
  obtain ⟨B, link⟩ := run g hg
  obtain ⟨Cs,⟨cargo⟩⟩ := charged B link
  let := hg.ci
  exact deliver B pad a addr (Panel.Law.canonical_rate hd.le)
    (fun i => (hg.good i).tower) link.node cargo

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
