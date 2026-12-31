module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fullness
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.KernelControl
public import OAI.NumberTheory.Langlands.Kindle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bright
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveShadow
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowTransition
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixLands
public import OAI.NumberTheory.Langlands.ED.Framed.FlatProductLaw.Flat
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalBesselAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusAPI.RenewalFocusAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StValid
import OAI.NumberTheory.Langlands.FormsBatch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint.Pulse.Focused
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Kiss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Envelope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rates
import OAI.NumberTheory.Langlands.FundamentalCurve.BrightStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.DevCap

/-!
# Fullness proof
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith Forms ED Mix Level Cardinal WireSys Filter
open scoped Ac InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

section Stable

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  [Points B.k] [Points.HeightAPI B.k]

omit [Points B.k] [Points.HeightAPI B.k] in
lemma wirePrices [HavePricing] (L : T.Level) [L.CoreScores] (p : L.opMeter.Priced) :
    ∀ X, 0 < L.wires.size X → (L.wires.meter X).Priced :=
  letI := CoreScores.play (L := L)
  fun _ => L.frame_good.pricedWire p

public lemma stable [HavePricing] [Points.AccessAPI B.k] (L : T.Level) [L.CoreScores]
    (p : L.opMeter.Priced) : L.Stable :=
  L.stable_of p (wirePrices L p)

public lemma coherentSt [T.WireTransition]
    [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.Stable]
    (p : ∀ L : T.Level, L.opMeter.Priced) : T.CoherentSt :=
  coherentSt_of p fun h => ⟨fun hf => wireRat_mono h hf,fun z _ _ _ hf => arrowTr_mono h hf z⟩

end Stable


variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]

omit [B.R.NeutralTensor] in
lemma spawn (q : LieQuotient T.K) [HaveAtlas] [B.R.FormComplete] :
    ∃ (L : ℝ) (t : Tape B.P L) (l : t.Label q.G), l.RunSetup (T.motion q) := by
  obtain ⟨A,h,hu⟩ := HaveAtlas.valid T
  exact ⟨_, _, A.proj (.lie q), ⟨⟨A.phase q,A.full,A.mult⟩,inferInstance,inferInstance,inferInstance⟩⟩

lemma current_frame :
    ∃ U : UFrame (ℕ × ℕ), U.f ≤ current ∧ U.CI := by
  have : current.NeBot := by
    rw [Filter.neBot_iff, Ne, ← empty_mem_iff_bot]
    intro h
    obtain ⟨_,he⟩ := (eventually_curry_iff.mp h).exists
    exact he.exists.choose_spec
  let u := Ultrafilter.of current
  have hu : (u : Filter _) ≤ current := Ultrafilter.of_le _
  refine ⟨⟨u⟩,hu,⟨Prod.fst,fun s hs => hu (eventually_curry_iff.mpr ?_)⟩⟩
  exact (show ∀ᶠ i in atTop, i ∈ s from hs).mono fun _ hi => Eventually.of_forall (fun _ => hi)

lemma prices [HavePricing] {k : Type} [Field k] [Uncountable k] {R : Arith} [R.Coherent]
    (s : k →+* R.k) : Signal.Prices s :=
  ⟨fun L => (HavePricing.priced L s).regular,
    fun L => (HavePricing.priced L s).carries⟩

lemma diagonal_unit {I : Type} {U : UFrame I} {R : Arith}
    {p : Passage U (fun _ => R) R} {f : Arith.Map R R} (d : Diagonal p f)
    (x : Mor (tUnit R.C) (tUnit R.C)) :
    p.unit.mor p.unit (fun _ => x) = f.cT.mapUnit x := by
  have e := d.mor R.unit R.unit x
  rw [d.unit,Bridge.via_mor] at e
  change _ = f.tc.unit.hom ≫ₐ f.c.map x ≫ₐ f.tc.unit.inv
  erw [← e]
  simp

variable [SecondCountableTopology T.K] [Division] [Algebra K0 B.k] [Points B.k]
  [Points.HeightAPI B.k] [Points.FramesAPI B.k]
  [Division.Laws] [Framed.FlatProductLaw] [DeviationAPI] [RelAPI] [Mix.LandsAPI]
  [VerticalAPI] [RunnerAPI] [BesselAPI] [FocusAPI] [HaveAtlas]

lemma lie_copies
    [Signal.Prices (ambientScalar B)] [RateLaw (ambientScalar B)] [B.R.FormComplete]
    (valid : B.heightScalar.Valid) (compat : ∀ a, B.scalar a = B.R.kEnd (algebraMap K0 B.k a))
    (height : B.heightScalar.IsHeight B.heightScalar.space)
    (q : LieQuotient T.K) [(lie q).CoreScores] [(lie q).Stable] [(lie q).Routes]
    [(lie q).Dev] [(lie q).Zoom]
    (hc : ∀ v, Continuous fun z => (lie q).stPull z v)
    (hr : (lie q).HasRuns) (hd : (lie q).DenseBrief) :
    let V := (T.motion q).heightRep B.heightScalar false
    V.CopiesBundles (fun z => (lie q).stLeft z) ∧ V.BesselNet := by
  obtain ⟨_,_,_,h⟩ := spawn q
  obtain ⟨Λ,ec⟩ := B.exists_ec
  obtain ⟨U,hu,ci⟩ := current_frame
  obtain ⟨p,f,r⟩ := RunnerAPI.ec (U := U) h valid ec
    (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans ec.large.cof_gt))
  have := forkLaw (ambientScalar B)
  refine ⟨Level.copies (B.prime ⟨2,Nat.prime_two⟩) hc
    (hasStreams hr hd U.f hu) r ?_ (reflections p valid height), ?_⟩
  · intro x y hx
    refine hx.kiss hx.focused (fun a => ?_)
    rw [diagonal_unit (Classical.choice r.diag)]
    exact (r.scalar a).symm.trans (congrArg _ (compat a))
  · intro U hU
    obtain ⟨g,hg,-,hm,-,hs,-⟩ := FocusAPI.narrow h hU zero_lt_one
    exact ⟨_,_,hm,hs,(BesselAPI.claims h valid).bessel false hg⟩

variable [HaveShadow] [HaveWireTransition] [Division.UnaryLaw] [Points.AccessAPI B.k]
  [Uncountable B.k] [HaveDiffuse] [HavePricing] [HorizontalAPI] [TowerAPI]
  [BasedLiftAPI false] [BasedTestAPI] [BasedUniqueAPI]

public theorem fullness
    (p : ∀ L : T.Level, L.opMeter.Priced) (hf : CanFrame B.k) (ha : PhiAmp B.k)
    (ctrl : T.KernelControl)
    (valid : B.heightScalar.Valid)
    (compat : ∀ a, B.scalar a = B.R.kEnd (algebraMap K0 B.k a))
    (height : B.heightScalar.IsHeight B.heightScalar.space) :
    T.Fullness := by
  have := B.formComplete
  have : ∀ L : T.Level, L.H.Coherent := fun L => (L.horiz_good false).coherent
  have : ∀ L : T.Level, L.Stable := fun L => stable L (p L)
  have := coherentSt p
  have : ∀ L : T.Level, L.Zoom := fun L => L.zoom (L.horiz_valid false) L.scales
  have : ∀ L : T.Level, L.Dev := fun L => L.dev (L.horiz_valid false)
  have : ∀ L : T.Level, L.Routes := fun L =>
    ⟨prices _,wirePrices L (p L),fun r hr => L.wires.exists_size hr.le,L.compress⟩
  have d (L : T.Level) := denseBrief_level L (p L) hf
  have := prices (ambientScalar B)
  have := rateLaw (HavePricing.full B.R).choose_spec (ambientScalar B)
  have := forkLaw (ambientScalar B)
  have r (L : T.Level) : L.HasRuns := by
    have := rateLaw (HavePricing.full L.H).choose_spec L.scalarHom
    intro x
    exact hasRuns ha (kindling L.scalarHom)
  refine ⟨dense_lie ctrl (r _) (d _), fun q j hj => ?_⟩
  obtain ⟨copies,bessel⟩ := lie_copies valid compat height q
    (stPull_cont ctrl (r _) (d _)) (r _) (d _)
  exact copies.surjective (fun _ => stLeft_one ..) ⟨j.toLinearMap.restrictScalars ℝ,j.norm_map⟩ hj bessel
