module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenAssay
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.Construct
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Certifies
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneBeam
import OAI.NumberTheory.Langlands.LatticeModifications.Part

/-!
# Width construction from a probing cover
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {s : Lab.Stencil σ ι}
    {r t c : ℝ} {H : Heart} {A : Mint H} [PricingAPI] [PrismLaw]

namespace Scene.Ready

variable {B : Scene L} {m : Seal.Mode} {T : Bedplate L B.seed} [SealLaw]
    {R R' : Roll B.seed (Line ℚ d) H.C} {u : R.Thread R'}

/-- The construction, using the sealed narrow plate and beams at both widths. -/
lemma widen (a : B.Ready) (b : T.Complete m)
    (cover : s.Covers L) (h : u.Casing) (v : A.Good c)
    (wide : ProbeBeam L s (R.post A.up) T.price T.gen t)
    (thin : ProbeBeam L s (R'.post A.up) (B.sec m).P.price (B.gen m) (r * t)) :
    (B.bedplate m).Widens T r ∧
      ∀ {i} {p d : B.seed.edge i i}, u.Wrapped p d → (B.bedplate m).Certifies T r p d := by
  obtain ⟨f, hf, dx⟩ := wide
  obtain ⟨g, hg, dy⟩ := thin
  have pc : (B.bedplate m).PairCharts T r f g :=
    Light.Shines.pairCharts v.metal cover hf hg dx h.high
  refine ⟨?_, fun hw _ w _ k => h.reassay_cuff v w k pc dx dy hw⟩
  obtain ⟨x⟩ := dx
  obtain ⟨y⟩ := dy
  obtain ⟨_, hp, _⟩ := h.probe_pin v x y
  obtain ⟨_, cp, k⟩ := lamp_prices cover v.metal d
  exact a.widens b pc.narrow (fun _ _ => m.complete (cp _)) (k hf) (k hg) hp

end Scene.Ready

namespace Bedplate.Anchored

variable {G : Graph} {S T : Bedplate L G} {m : Seal.Mode} {θ : S.C ⟶ T.C}
    {R R' : Roll G (Line ℚ d) H.C} {u : R.Thread R'}
    {f : Light T.C A.metal d} {g : Light S.C A.metal d}

lemma assay_cover (a : S.Anchored m) (w : S.Widening T r θ)
    (cover : s.Covers L) (h : u.Casing) (v : A.Good c)
    (hf : Light.Shines f L s T.price t)
    (dx : Light.Draws f (R.post A.up) T.gen)
    (hg : Light.Shines g L s S.price (r * t))
    (dy : Light.Draws g (R'.post A.up) S.gen) :
    θ ≫ f = g := by
  obtain ⟨_, cp, k⟩ := lamp_prices cover v.metal d
  obtain ⟨x⟩ := dx
  obtain ⟨y⟩ := dy
  obtain ⟨_, hp, _⟩ := h.probe_pin v x y
  exact a.square (fun _ _ => m.complete (cp _)) w (k hf) (k hg) ⟨_, hp.pinned.banding⟩

end Bedplate.Anchored

end OAI.NumberTheory.Langlands.LatticeModifications
