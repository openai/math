module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveProjectedMotion.OrbitsProjectedMotion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.WspLaws.WspEval
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Assembling projected motion. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Jet Level

variable [Arith.HaveCanSpec] [HaveSpectrum] [EvalGapKit]
    [SingleLevelActionAPI] [HaveRestoration]
    {B : Base} [B.Valid] [B.R.Ambient]
    {T : Tower B} [T.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G} (h : T.Proj m f)
include h

theorem Proj.coreStab_iff (hm : m.IsLevel) (p) (e : B.P.Eval p) (w : TimeGroup G) :
    CoreStab m.sample p e w ↔ ∃ z ∈ (T.primePt p e).D, f z = w := by
  have q := h.quotientPoints hm
  let x := (full : T.Level).compactPt (some p) e
  have act := hm.sampleAction
  have wsp := hm.structured.toWspLaws
  rw [← tanStab_iff_coreStab _ m.D (fun _ => act.D_mem)
    (fun _ x _ z => act.D_eval z x)]
  have : (B.P.spec p).Good := inferInstanceAs (B.prime p).canSpec.Good
  have ex := @point_compactPt _ inferInstance T full _ (some p) e
  have r := HaveRestricts.realize q.le e.point
  have e' : m.D.restrictSpec e.point = (q.restrict x.pt).toPoint :=
    r.symm.trans (congrArg (m.D.sub.restrictSpec T.D.sub) ex.symm)
  rw [wsp.tanStab_iff _ e']
  constructor
  · intro hw
    obtain ⟨z,hz,hx⟩ := q.stabilizer x.pt hw
    exact ⟨z, CompactPt.pt_injective hx,hz⟩
  · rintro ⟨z, hz : z • x = x, rfl⟩
    exact (q.smul z x.pt).symm.trans (congrArg _ (congrArg CompactPt.pt hz))

variable [SetupAPI] [MotionAPI]

theorem Proj.retainedAux (hm : m.IsLevel) {p} (hp : p ∈ m.retained) (e : B.P.Eval p)
    {z : T.Z} (hz : z ∈ (T.primePt p e).D) :
    f z ∈ Subgroup.zpowers (pitch p (m.h p e)) := by
  obtain ⟨_,_,hf,hl⟩ := hm.exists_witness
  rw [← phase_stab hl hf hp, h.coreStab_iff hm]
  exact ⟨z,hz,rfl⟩

theorem Proj.goodAux
    (hm : m.IsLevel) {L} {t : Tape B.P L} {l : t.Label G}
    (hl : l.Phase m) (hf : t.Full) {p} (hp : p ∈ t.uses)
    (hgood : goodPrime T.K (FinPlace.ratEquiv.symm p) {k | f (1, k) = 1}) :
    l.LocalAt p (fun e => (f (pitch p (T.primePt p e).displacement)).2) := by
  have vis (e : B.P.Eval p) : CoreVisible m.sample p e := by
    intro g hg
    obtain ⟨⟨a,k⟩,hx,he⟩ := (h.coreStab_iff hm ..).mp hg
    have ea : a = 1 := (h.timePreserving.fst (a,k)).symm.trans (congrArg Prod.fst he)
    subst a
    exact congrArg Prod.snd (he.symm.trans (hgood _ (T.rational_primePt p e) _ hx))
  have mo := MotionAPI.motion hl.jetSetup hf
  obtain ⟨k,-,hk⟩ := mo.restore hp vis
  convert hk using 1
  funext e
  let z := pitch p (T.primePt p e).displacement
  have hz : z ∈ (T.primePt p e).D := by
    have hd := (T.primePt p e).displacement_mem
    rwa [T.rational_primePt, Place.finite_period, FinPlace.q_rat,
      FinPlace.p_ratEquiv_symm] at hd
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp
    ((mo.local_iff hp hk e (f z)).mp ((h.coreStab_iff hm ..).mpr ⟨_,hz,rfl⟩))
  have he : (j : ℝ) * logPrime p = 1 * logPrime p := by
    simpa [z,pitch] using congrArg Multiplicative.toAdd
      ((congrArg Prod.fst hj).trans (h.timePreserving.fst z))
  rw [mul_left_inj' (logPrime_pos p).ne'] at he
  have hj' : j = 1 := by exact_mod_cast he
  rw [hj', zpow_one] at hj
  exact congrArg Prod.snd hj.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
