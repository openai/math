module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.JetGeneration
public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerSeed
public import OAI.Analysis.Nash.Theory

import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerSeedSupply
import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerFiltrationExperiments
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeJetSections
import OAI.NumberTheory.Transcendence.IteratedPeriods.JetTransport
import OAI.NumberTheory.Transcendence.IteratedPeriods.DetectorJetFrame
import OAI.NumberTheory.Transcendence.IteratedPeriods.TwistedComparisonFrames
import OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeBlockSplitting
import OAI.NumberTheory.Transcendence.IteratedPeriods.TensorVariationRules
import OAI.Analysis.Nash.TheoryProof
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens

/-!
# Jet generation by Kummer experiments

Tensoring with pairs of Kummer variations increases the order detected by
the filtration tests. A finite family of such tests gives a diagram of
Hodge and étale actions whose specialization detects the prescribed jet.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups Filter Topology Schanuel.Specialization Schanuel.Flags OAI.Analysis.Nash
open scoped Kronecker

variable {ι : Type} [Fintype ι] {x : ι → ℂ}
  {I : Type} [Fintype I] [DecidableEq I]
  (k : KummerSeed x)

variable {B : PuncturedLineFamily x} {e : Type} [Fintype e] [DecidableEq e]

structure IntertwinesActions (S : ArithmeticLineVariation B e) (j : ℕ) (b : FilteredTests e I)
    (T : TensorFiltrationExperiment x I) : Prop where
  hod (t) : b.Intertwines (twistHodgeAction j (S.hod x 0) t).val (T.b.hodgeAction x 0 t).val
  deck (y σ) : b.Intertwines (twistEtaleAction j (S.deck y) σ).val (T.b.etaleAction y σ).val
  aux : S.aux ⊆ T.b.auxiliaryFunctions

def RealizedFiltrationTests (S : ArithmeticLineVariation B e) (j : ℕ) (b : FilteredTests e I) : Prop :=
  ∀ F ∈ b.frames, ∃ T : TensorFiltrationExperiment x I, T.taylorFrame = F ∧ IntertwinesActions S j b T

variable {S : ArithmeticLineVariation B e} {j : ℕ} {b : FilteredTests e I}

lemma RealizedFiltrationTests.extend [NashTheory] (h : RealizedFiltrationTests S j b) :
    RealizedFiltrationTests S (j+1) (KummerPair.extendTests (aclQ x) k.logScale b) := by
  rintro _ ⟨F,hF,u,v,rfl⟩
  obtain ⟨T,rfl,t⟩ := h _ hF
  obtain ⟨a,ha,hx⟩ := NashTheory.exists_nash_of_mem u.prop
  obtain ⟨a',ha',hx'⟩ := NashTheory.exists_nash_of_mem v.prop
  refine ⟨T.tensor ((k.experiment a ha).tensor (k.experiment a' ha')), ?_, ?_, ?_,
    fun _ f => Or.inl (t.aux f)⟩
  · rw [TensorFiltrationExperiment.taylorFrame_tensor, TensorFiltrationExperiment.taylorFrame_tensor,
      k.taylorFrame_experiment ha u hx, k.taylorFrame_experiment ha' v hx']; rfl
  · intro z
    dsimp only [TensorFiltrationExperiment.tensor]
    rw [TensorVariation.tensor_hodgeAction, TensorVariation.tensor_hodgeAction, glTens_val, glTens_val, KummerSeed.experiment_hodgeAction, KummerSeed.experiment_hodgeAction,
      twistHodgeAction_nat, pow_succ', mul_smul, gl_smul_val]
    exact KummerPair.intertwines_extend (t.hod z) _
  · intro y σ
    dsimp only [TensorFiltrationExperiment.tensor]
    rw [TensorVariation.tensor_etaleAction, TensorVariation.tensor_etaleAction, glTens_val, glTens_val, KummerSeed.experiment_etaleAction, KummerSeed.experiment_etaleAction,
      twistEtaleAction, pow_succ', mul_smul, gl_smul_val]
    exact KummerPair.intertwines_extend (t.deck y σ) _

theorem RealizedFiltrationTests.exists_increasesOrder [NashTheory] [KummerSeedSupply] (h : RealizedFiltrationTests S 0 b)
    (c : FramedConnection (aclQ x) e ι) (j : ℕ) :
    ∃ (J' : Type) (_ : DecidableEq J') (_ : Fintype J') (g : FilteredTests e J'),
      IncreasesOrder c.zerothOrder b g j ∧ RealizedFiltrationTests S j g := by
  obtain ⟨k⟩ := KummerSeedSupply.exists_seed x
  induction j with
  | zero => exact ⟨I, _, _, b, .zero .., h⟩
  | succ j ih =>
    obtain ⟨J',_,_,g,amp,hg⟩ := ih
    exact ⟨J' × KummerPair.Index, _, _, _, amp.trans (KummerPair.increasesOrder k.logScale_ne_zero _ c.zerothOrder_smul), hg.extend k⟩

/-! ## Initial condition -/
variable {n : Type} [Fintype n] [DecidableEq n] {U : Set (ι → ℂ)} {P : ComparisonFamily U n}
  {et : (ι → ℂ) → GalC → GL n ℤ_[2]} {m : ℕ}
  (s : DetectorSeed x P et m)

local notation "iC" => Int.castRingHom ℂ

namespace DetectorJetFrame

variable {s} (c : DetectorJetFrame s)

def rescaled (b : ℕ) : TensorFiltrationExperiment x s.e :=
  let g := fun z : (ι → ℂ) × ℂ => (z.1, b * z.2)
  let f := fun z => withLineCoordinate (g z).1 (g z).2
  have hg : AnalyticAt ℂ g (x,0) :=
    analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)
  have hf : AnalyticAt ℂ f (x,0) := by
    apply AnalyticAt.pi
    rintro (_|i)
    · exact analyticAt_snd.comp hg
    · change AnalyticAt ℂ (fun z : (ι → ℂ) × ℂ => z.1 i) _
      exact (NashAt.eval i).analyticAt.comp analyticAt_fst
  { b := .prim s.S (fun _ => b) (.const (.natCast _))
    warm := s.warm
    chart := c.chart.comp f
    motion := FilteredFrameFamily.Transverse.comp (by simpa [f, g] using c.transverse) hf
    realizes := by
      have tg := hg.continuousAt.tendsto
      have tf := hf.continuousAt.tendsto
      rw [show g (x,0) = (x,0) by simp [g]] at tg
      rw [show f (x,0) = withLineCoordinate x 0 by simp [f, g]] at tf
      filter_upwards [tg.eventually s.agrees, tf.eventually c.localFrame.realizes] with z agree hz
      change FrameRealizesFiltration _ (hodgeF (s.E.hodgeAction (withLineCoordinate _ _))) at hz
      rw [agree] at hz
      rw [TensorVariation.prim_hodgeAction, mul_comm]
      exact hz }

lemma realizedFiltrationTests : RealizedFiltrationTests s.S 0 c.detector.tests := by
  rintro _ ⟨b,rfl⟩
  refine ⟨c.rescaled b, rfl, ?_, ?_, fun _ hf => Or.inr hf⟩
  · intro t
    dsimp only [rescaled]
    rw [TensorVariation.prim_hodgeAction, zero_mul, Path.segment_same, twistHodgeAction_nat, pow_zero, one_smul]
    exact c.detector.intertwines _
  · intro y σ
    rw [twistEtaleAction, pow_zero, one_smul]
    exact c.detector.intertwines _

end DetectorJetFrame

/-! ## Final integration -/

lemma mul_twisted_matrix {R : Type} [CommRing R]
    (r : Rˣ) (E : GL e R) (A : Matrix e n R) (N : GL n R) (j q : ℕ)
    (h : A * (r^q • N).val = E.val * A) :
    (r^j • E).val * A = A * (r^(j+q) • N).val := by
  rw [pow_add, mul_smul, gl_smul_val, gl_smul_val, Matrix.mul_smul, h, Matrix.smul_mul]

lemma exists_jetGenerationDiagram
    {g : FilteredTests s.e I} (hg : RealizedFiltrationTests s.S j g) (p : FiltrationProgram g)
    (cv : p.HasInjectiveTests)
    (T : Frame n ℂ → Prop)
    (run : ∀ (A : p.D → Arc I) (tr : ∀ d, (A d).Transverse),
      (∀ d, taylorFrame (tr d).1 = p.frame d) →
      ∃ (Z : Arc (s.e × p.V)) (F : Frame n ℂ), Z.Transverse ∧
        (directSumArc A).Surj Z (p.wire.map iC) ∧
        F.Inj (Z.atPt 0) ((p.pin s.i).map iC) ∧ T F) :
    ∃ d : JetGenerationDiagram x (P.hodgeAction x) et, d.q = j + s.q ∧ T d.F := by
  choose ex tf runs using fun d => hg _ (p.mem d)
  have tr := fun d => (ex d).transverse
  obtain ⟨Z,F,tz,sur,inj,h⟩ := run _ tr tf
  obtain ⟨d,_⟩ := cv p.mark
  refine ⟨{
    q := _
    I := I
    D := p.D
    nd := ⟨d⟩
    ex := ex
    stack_tr := transverse_directSumArc tr
    A := s.e × p.V
    Z := Z
    z_tr := tz
    wt := fun i => s.S.wt i.1 + 2*j
    h := fun t => glBlockDiagonal (fun _ => twistHodgeAction j (s.S.hod x 0) t)
    adapted := IsWeightAdapted.directSum fun _ => (DetectorSeed.isWeightAdapted s).twistHodgeAction j
    deck := fun y σ => glBlockDiagonal (fun _ => twistEtaleAction j (s.S.deck y) σ)
    F := F
    π := p.wire
    j := p.pin s.i
    surj := sur
    inj := inj
    π_hod t := p.wire_intertwines (fun a => (runs a).hod t)
    j_hod t := p.pin_intertwines ?_
    π_et y σ := p.wire_intertwines (fun a => (runs a).deck y σ)
    j_et := ⟨s.B.U, s.B.isOpen.mem_nhds s.B.center, ?_⟩
  }, rfl, h⟩
  · have h := s.i_hod _ s.B.center t
    rw [twistHodgeAction_nat] at h
    simpa only [twistHodgeAction_nat] using
      mul_twisted_matrix _ _ _ _ j s.q h
  · intro y hy σ hy' ok
    apply p.pin_intertwines
    exact mul_twisted_matrix _ _ _ _ _ _ (s.i_et y σ hy hy' (fun _ hf => ok d _ ((runs d).aux hf)))

open scoped Matrix.Norms.Elementwise in
public theorem JetGeneration.of_kummerSeeds [NashTheory] [KummerSeedSupply] : JetGeneration where
  generate {ι n} _ _ _ _ {x U P et m v J} ai seed row jet N := by
    obtain ⟨s,le⟩ := seed m N
    obtain ⟨c⟩ := nonempty_detectorJetFrame s
    obtain ⟨d,scan⟩ := exists_jetTransport s.good s.center ai
    obtain ⟨I,_,_,g,amp,hg⟩ :=
      c.realizedFiltrationTests.exists_increasesOrder (projectedFramedConnection (s.E.comparison (withLineCoordinate x 0)) c.rowSpace d) (m+1)
    obtain ⟨z,ne,hn⟩ := s.i_nash
    let r := z • s.i.map iC
    have sur (u) : ∃ w ∈ dualFiltration (c.chart.frame (withLineCoordinate x 0)) (c.cutoff+(m+1)), w ᵥ* r = u := by
      obtain ⟨w,hw,h⟩ := c.surjective_rows (z⁻¹ • u)
      exact ⟨w,hw,by rw [vecMul_smul, h, smul_inv_smul₀ ne]⟩
    have map : NashAt x (fun y => s.E.comparisonMatrix (withLineCoordinate y 0) * r * (P.comparisonMatrix y)⁻¹) := by
      simp only [r, Matrix.mul_smul, Matrix.smul_mul]
      exact hn
    obtain ⟨p,t,tar,win⟩ :=
      scan.exists_filtrationProgram s.good s.center c.localFrame c.transverse c.detector amp sur map row jet
    have read (u) : u ᵥ* s.i.map iC = z⁻¹ • u ᵥ* r := by
      rw [vecMul_smul, inv_smul_smul₀ ne]
    obtain ⟨a,q,h⟩ := exists_jetGenerationDiagram s hg p win.cover (JetAdaptedFrame m (v x) J) fun A tr tf =>
      win.exists_arcDiagram (by omega) A tr tf s.i (minj_iff_leftInverse.mp s.i_inj)
        (inv_ne_zero ne) (by rw [read, tar]) (fun w hw => (read w).symm ▸ J.smul_mem _ hw)
    exact ⟨a,by omega,h⟩

public theorem JetGeneration.holds : JetGeneration :=
  @JetGeneration.of_kummerSeeds NashTheory.holds KummerSeedSupply.holds

end OAI.NumberTheory.Transcendence.IteratedPeriods
