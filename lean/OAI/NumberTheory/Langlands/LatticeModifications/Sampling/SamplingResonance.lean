module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.HarvestSampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Salinity
public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Traditional

/-!
# Sampling with its measured cost

Statement of the sampling theorem, working directly with plaque
charges and analytical comparisons on arcs. The measured cost is
given by actual cuts and is independent of cutting system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall Filter _root_.Topology Brackish

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
    {T : Trait S} {F : FieldOver R.toGround} {D : Setting R}
    {M : Model O T} {r : Reading D O} (N : Precision S)
    {d : ℕ} {s : M.deck.special.gd.Pixel} {H : Hasse s d}
    (Z : Set (M.deck.space F.ring)) {C : Scene S F}

/-- Potential passes the sampler hypotheses. Comparison according
to Quays; positive-precision requirement can use some framing. -/
structure Passes (ct : M.deck.Activation r C) (s : M.deck.special.gd.Pixel)
    (Z : Set (M.deck.space F.ring)) (L : EPicR s.gd)
    (a : D.Stone) (b : EReal) (u : C.Strings → EReal) : Prop where
  tests : Quays.Traditional ct s Set.univ L a b u
  location x : u x < b → ∃ f : C.Framed, f.strings = x ∧ ct.pt a f 0 ∈ Z

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [Good (pt R.k)] [ChartChow R.k] (k : Ledger H r)

/-- The list conclusion, charged with measured weights.
`success` is the nontrivial case, where the value test would not
already be won by returning stop itself. -/
structure HeardList (ct : M.deck.Activation r C) (ξ ε c D₀ j : ℝ)
    (L : Patrol D.plaques C.Strings) : Prop where
  count (ω : Brine D) :
    ENNReal.ofReal j ^ d * ∑ r, (L.trial r).card * ticketWeight ω (L.plaque r) ≤
      ENNReal.ofReal (1 + ε) * k.total ω
  harvest (wt : PlaqueRoot D.plaques → ℝ) :
    (∀ p, 0 ≤ wt p) →
    j ^ d * L.total wt ≤ (1 + ε) * k.integral wt
  safe : ∀ a r, ∀ x ∈ L.trial r, ∀ g ∈ (L.plaque r).occ a,
    (World.plain C).Safe ct s a (g • x) c
  success {ι : Type} (a : ι → D.Stone) (b : EReal) (u : ι → C.Strings → EReal) (F : ℝ) :
    (∀ i, Passes ct s Z H.line (a i) b (u i)) →
    min b (⨅ i, ⨅ x, u i x) = F →
    ↑(F + ξ : ℝ) < b →
    ∃ i, L.Hits (a i) (fun g x =>
      Tested c D₀ j (F+ξ) (fun t => sInf (u i '' C.ball (g • x) t)))

/-- Adapter for the abstract patrol-list API. -/
def resonantTest (ct : M.deck.Activation r C) (wt : PlaqueRoot D.plaques → ℝ) :
    WallTest D.plaques C.Strings :=
  { acoustic ct s Z H.line d wt (k.integral wt) with admissible := Passes ct s Z H.line }

theorem HeardList.hasList {ct : M.deck.Activation r C} {ξ ε c D₀ j : ℝ}
    {L : Patrol D.plaques C.Strings} (h : HeardList Z k ct ξ ε c D₀ j L)
    (wt : PlaqueRoot D.plaques → ℝ) (hw : ∀ p, 0 ≤ wt p) :
    (resonantTest Z k ct wt).HasList ξ ε c D₀ j :=
  ⟨L, h.harvest wt hw, h.safe, h.success⟩

/-- Selection suitable for the global calibration of Salinity. -/
structure Shoal (M : Model O T) (s : M.deck.special.gd.Pixel) (d : ℕ) : Prop where
  valid : M.deck.Valid
  selects : M.deck.Selects s
  dim : d = Nat.card S.Rung + Nat.card Empty

def Shoal.coast (h : Shoal M s d) (r : Reading D O) : Salt.Coast D O Empty d :=
  ⟨r,M.deck,s,h.valid,h.selects.proper,h.dim⟩

/-- Sampling at fixed tags and even under deep changes
(in particular at common rescaling). Cost by this actual cutting
system, agreeing with calibrated intersection. -/
structure Resonance : Prop where
  audit : Audit k
  shoal : Shoal M s d
  wave (ω : Brine D) : ∃ ν, Salt.Waves S ω ν
  finiteness (ω : Brine D) : k.total ω ≠ ⊤ ↔ MildOn r ω s
  intersection {ω : Brine D} {ν : D.Trace} : Salt.Waves S ω ν →
    ∀ t : Salt.Scoop (shoal.coast r) ω ν,
      (k.total ω).toReal = t.area (List.replicate d H.line)
  fixed {C : Scene S F} (ct : M.deck.Activation r C)
      (tune : Tuned ct N) (ξ : ℝ) (hξ : 0 < ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c D₀, 0 < c ∧ c < D₀ ∧
      ∀ᶠ j in 𝓝[>] (0 : ℝ), ∃ L, HeardList Z k ct ξ ε c D₀ j L
  scale (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖) (C₀ : Scene S F)
      (ξ : ℝ) (hξ : 0 < ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c D₀ B, 0 < c ∧ c < D₀ ∧
      ∀ᶠ j in 𝓝[>] (0 : ℝ), ∀ (C : Scene S F) (ct : M.deck.Activation r C),
        Tuned ct N → ‖ct.t - t‖ ≤ Real.exp (-B) → C₀.TagsNear C B →
          ∃ L, HeardList Z k ct ξ ε c D₀ j L

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
