module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.OnCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.OpenSolo
public import OAI.NumberTheory.Langlands.Picard
import OAI.NumberTheory.Langlands.PicardUniqueness

/-!
# Consolidation: candidate comparison and recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

open Sites Forms Product HeckeLFunctions HeckeLFunctions.Lift

/-- All requirements for recovery: base data (incl instance parameters),
laws, actual candidate, labels, harmonic identification.

Compare any two such via `aligned`, `readback`, `compass`, `aligned_tone`.
If additionally each satisfies OffLaw, transport by OffLaw.transport with
that compass and tone (intertwine).
-/
structure Pass {k : Type} [Field k] [Points k]
    {G : Ground} [G.Places] [GalCompact G.K] [Stabilizers G.K]
    {D : Display k} (S : Deck D G.Z) (M : Marks G.Pt D)
    (V : Harmonic G.K) (o : G.Retained) (d : Product.Div G →ₗ[ℝ] ℝ) : Prop where
  read : HaveReadback
  cal : Setup.HaveCalipers k
  omega : HaveOmega k
  site : IsSite D
  [continuous : ContinuousConstSMul G.Z G.Pt]
  orbits : G.OrbitRules
  candidate : Candidate S M
  labels : Nonempty (Labels G)
  stab : StabProjection G.K
  dist : PrimeDistribution G.K
  solo : ∃ l : (notes M o).Leaf V, Solo G S l d

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Sites Forms Recovery Product HeckeLFunctions HeckeLFunctions.Lift

variable [HaveCurve] [HaveReadback] [HavePrimeDistribution]
  {B : Base} [B.Valid] [B.R.NeutralTensor]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
  [Points B.k] [HaveOmega B.k] [Setup.HaveCalipers B.k]

local notation "L" => (Level.full : T.Level)

local instance recGalCompact : GalCompact T.recGround.K := inferInstanceAs (GalCompact T.K)
local instance recStabilizers : Stabilizers T.recGround.K := inferInstanceAs (Stabilizers T.K)

theorem pass
    (h : T.UnarySimple) (h' : T.OverSimple)
    (V : Harmonic T.K) (o : T.recGround.Retained)
    (x : (L).XSolo V o) (c : (L).CSolo V o) :
    Pass T.recDeck (L).onStack V o (L).divDeg ∧ Pass T.overDeck (L).line V o (L).divDeg :=
  let rx := T.recCandidate h
  let rc := T.overCandidate h'
  let s : StabProjection T.K := inferInstance
  let p : PrimeDistribution T.K := inferInstance
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    rx, ⟨T.recLabels⟩, s, p, x⟩,
   ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    rc, ⟨T.recLabels⟩, s, p, c⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Compass

open GlobalLanglandsGroup

variable {K L : Type}
  [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [Group L] [TopologicalSpace L] [GalCompact L] [Stabilizers L]
  (c : Compass K L) {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

theorem field_frobs {v : FinPlace F} {z} (hz : z ∈ frobs K ι v) :
    c.field ι z ∈ frobs L ι v := by
  obtain ⟨ht,x,hx,h⟩ := hz
  exact ⟨by rw [field_time]; exact ht,c.pt x, (place ..).trans hx,(field_stabilizer ..).mpr h⟩

theorem field_picard [HasPicard K] [PicardFinite K] [PrimeDistribution K]
    [HasPicard L] [PicardFinite L] (z) :
    picard L ι (c.field ι z) = picard K ι z := by
  have he : (picard L ι).comp ⟨(c.field ι).toMonoidHom,(c.field ι).continuous⟩ = picard K ι := by
    rw [← picard_unique_frobs]
    intro η
    filter_upwards [picard_character_frobs L ι η] with v h w hw
    exact h _ (field_frobs c ι hw)
  exact DFunLike.congr_fun he z

end OAI.NumberTheory.Langlands.FundamentalCurve.Compass
