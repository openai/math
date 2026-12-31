module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finale.Transport
public import OAI.NumberTheory.Langlands.LevelActionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet.RingletFlashes
public import OAI.NumberTheory.Langlands.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArtinLaw
import all OAI.NumberTheory.Langlands.FundamentalCurve.CoverProof
import OAI.NumberTheory.Langlands.Pitch
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleTransition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.FamilyQuotient.SampleProjectionAction
import OAI.NumberTheory.Langlands.ScalarQuotient
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Recognition via horizontal covers and pitch

Here:
* `ECStep` states the assertion we'll want over an existentially closed base.
* `serves` produces the quotient from the tower and detects pitches.
* `pointwise` reads off recognition from this quotient (at every retained prime).
* `relay` concludes on the original base.
The final assembly is in a closure module.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
open ArithmeticIntersections Arith _root_.Filter _root_.MeasureTheory Set
open scoped _root_.Topology

open Function Fwd.Pose

/-- Conclusion everywhere, for a genuine motion. -/
def Pointwise {R : Arith} {P : PrimePlaces R} {G : Type} [Group G]
    [TopologicalSpace G] (m : PrimeMotion P G) : Prop :=
  ∃ α : AbsGal ℚ →ₜ* G, Surjective α ∧
    ∀ v : FinPlace ℚ, v.p ∈ m.retained →
      (∀ g, AbsGal.degree _ g = 1 → α (v.loc.galMap g) = 1) ∧
      ∀ e, IsConj (m.h v.p e) (α (v.loc.galMap (AbsGal.aFrob _)))

/-- Finite phase with a cofinite motion on an EC base. No fixed bandwidth. -/
def ECStep : Prop :=
  ∀ (B : Base) [B.Valid]
    {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G]
    (m : PrimeMotion B.P G), m.retained ∈ cofinite →
      ∀ {L} {t : Tape B.P L}, t.Full → ∀ l : t.Label G, l.Phase m → Pointwise m

section
variable {B : Base} [B.Valid]

/-- Every such phase is served by the tower, with pitch detection at the
retained primes. -/
def Serves (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) {G : Type} [Group G] [TopologicalSpace G]
    (m : PrimeMotion B.P G) : Prop :=
  ∃ π : T.Z →ₜ* G, Surjective π ∧
    ∀ p ∈ m.retained, ∀ (e : (B.prime p).Eval) (z : T.Z), Tangent T p e z →
      ∀ j : ℤ, z.1.toAdd = j * logPrime p → π z = m.h p e ^ j

section
variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

theorem pointwise (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    [ComponentArtin T.K] [Stabilizers T.K] [StabProjection T.K] (stab : Stabilized T)
    (m : PrimeMotion B.P G) (s : Serves T m) : Pointwise m := by
  obtain ⟨π, onto, detect⟩ := s
  have localConst : IsLocallyConstant (π : TimeGroup T.K → G) :=
    fun U ↦ (isOpen_discrete U).preimage π.continuous
  obtain ⟨b, hb, fac⟩ := Finale.locallyConstant_descend localConst
  let α : AbsGal ℚ →ₜ* G := {
    toFun := b
    map_one' := by simpa using fac 1
    map_mul' := by
      intro g h
      obtain ⟨z, rfl⟩ := TimeGroup.gal_surjective T.K g
      obtain ⟨w, rfl⟩ := TimeGroup.gal_surjective T.K h
      rw [← map_mul, fac, fac, fac, map_mul]
    continuous_toFun := hb.continuous }
  have fac : ∀ z, α (TimeGroup.gal T.K z) = π z := fac
  refine ⟨α, fun g ↦ ?_, fun v hv ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := onto g
    exact ⟨_, fac z⟩
  · intro g d
    obtain ⟨x, z, r, k, gal, time⟩ := Finale.tangent_lift (K := T.K) v g 0 (by simp [d])
    obtain ⟨e, he⟩ := stab.of_point v x r
    rw [← gal, fac, detect _ hv e z (he z k) 0 time, zpow_zero]
  · intro e
    obtain ⟨x, z, r, k, gal, time⟩ := Finale.tangent_lift (K := T.K) v
      (AbsGal.aFrob _) 1 (by simp [AbsGal.degree_aFrob])
    obtain ⟨y, r', he⟩ := stab.of_eval v e
    obtain ⟨u, hu⟩ := (x.place_eq_place (.id ℚ) y).mp (r.trans r'.symm)
    let w : T.Z := ZF.subtype T.K _ u
    change w • x = y at hu
    have t : w * z * w⁻¹ ∈ y.D := by
      rw [← hu, PlacePt.mem_D, mul_smul, inv_smul_smul, mul_smul, (x.mem_D z).mp k]
    rw [← gal, fac]
    refine (isConj_iff.mpr ⟨π w, ?_⟩).symm
    rw [← map_mul, ← map_inv, ← map_mul, detect _ hv e _ (he _ t) 1, zpow_one]
    change (w.1 * z.1 * w.1⁻¹).toAdd = _
    rwa [mul_comm w.1, mul_inv_cancel_right]

end

/-!
The proofs of `levelCover` and `stable` are adaptations of `FundamentalCurve.CoverProof` and
`OAI.NumberTheory.Langlands.Pitch`; the point here is that neither fact needs a tape of standard
bandwidth.
-/

open FundamentalCurve TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}
    {L : ℝ} {t : Tape B.P L} {l : t.Label G}

section

variable [SingleLevelActionAPI] [ScalarLevelAPI] [HaveTapeSource] [KernelAPI] [HaveTiltTrick]

private theorem levelCover (hl : l.Phase m) (laws : m.sample.OptimizerLaws) :
    IsCover B m.D := by
  have h := laws.toAction
  have hn := ScalarLevelAPI.level B
  let q : G →ₜ* Unit := 1
  have tr : m.Transition B.P.scalarMotion (map q) :=
    ⟨.map _, .of_forall (fun _ _ => Prod.ext rfl (Subsingleton.elim ..))⟩
  have hq : Surjective q := fun _ => ⟨1, Subsingleton.elim ..⟩
  have quotient : m.D.QuotientAction B.D scalar.toMonoidHom :=
    (tr.projects hq hl.motion.sparse hn.retained_mem).quotient.quotient h hn.sampleAction
  exact {
    complete := h.D_complete
    continuous := h.D_continuous
    fix := quotient.fix_fiber
    extends_scalar := quotient.comp_le
    scales := laws.D_scales
    dense := laws.D_dense
    regular := label h hl.source_good.toRankLaws hl.source_good.sectionLaws
  }

end

private theorem stable [HaveTiltTrick] [Jet.SetupAPI] [Jet.MotionAPI]
    (ht : t.Full) (hl : l.Phase m) (laws : m.sample.OptimizerLaws)
    {p} (hp : p ∈ m.retained) (e z) :
    m.D.TanStab (B.P.spec p) e z ↔ z ∈ Subgroup.zpowers (m.alpha p e) := by
  have h := laws.toAction
  exact (Jet.tanStab_iff_coreStab m.sample m.D
    (fun _ _ => h.D_mem _) (fun _ _ _ _ => h.D_eval ..)
    p e z).trans (Jet.phase_stab hl ht hp e z)

private theorem tangent [TangentAPI]
    {T : Tower B} {p} [(B.P.spec p).Good] {e z}
    (h : Tangent T p e z) : T.D.TanStab (B.P.spec p) e z := by
  intro X a ha
  apply tendsto_nhds_unique (e.tendsto_tanDist ..)
  apply (h X a ha).congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  let s := B.P.spec p
  change e.dx (s.sp 0 d _ a) (s.sp 0 d _ _) / d = _
  erw [e.winDist_duration, show width 0 d = d by simp [width, hd.le],
    mul_div_cancel_left₀ _ hd.ne']
  rfl

/-- The motion on our original bandwidth is served at every retained prime. -/
theorem serves
    [SingleLevelActionAPI] [ScalarLevelAPI] [HaveTapeSource] [KernelAPI] [HaveTiltTrick]
    [Jet.SetupAPI] [Jet.MotionAPI] [TangentAPI]
    [CoverRealizationAPI] [TowerCompletionAPI] [TransitionAPI]
    (T : Tower B) [T.Valid] (ht : t.Full) (hl : l.Phase m)
    (laws : m.sample.OptimizerLaws) : Serves T m := by
  obtain ⟨n, hn, _, le⟩ := CoverRealizationAPI.realize B _ (levelCover hl laws)
  obtain ⟨f, hf⟩ := Tower.Valid.exists_proj (T := T) n hn
  refine ⟨(ContinuousMonoidHom.snd _ _).comp f,
    Prod.snd_surjective.comp (hf.surjective hn), ?_⟩
  intro p hp e z hz j hj
  change (f z).2 = _
  have := hl.motion.places.spec hp
  have hn' := (tangent hz).project (hf.quotient hn).comp_le
  have hm' : m.D.TanStab (B.P.spec p) e (f z) :=
    hn'.project (f := MonoidHom.id _) le
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((stable ht hl laws hp e _).mp hm')
  rw [← hf.timePreserving.fst z, ← hk] at hj
  have kj : (k : ℝ) = j :=
    mul_right_cancel₀ (logPrime_pos p).ne' (by simpa [PrimeMotion.alpha] using hj)
  rw [← hk, show k = j by exact_mod_cast kj]
  rfl

end

open TapeMap

/-- Pass to an existentially closed base. -/
theorem relay
    [SeparationTransport] [OC.BaseAPI] [OC.Transport] [ExistsECAPI]
    [HaveTiltTrick] [HaveCanSpec] [EvalRank] [PhaseAPI] [EvalMPAPI]
    (step : ECStep) : Component := by
  intro B b L t v ht hcof G _ _ _ _ _ _ l gl graphs tax h flashes hues
  have := b.full
  have := b.trimmed
  have : B.R.Ambient := by
    have inf : t.uses.Infinite := by
      simpa using (show t.usesᶜ.Finite from hcof).infinite_compl
    let j := inf.natEmbedding
    exact HaveTiltTrick.ambient (fun n => B.prime (j n)) (fun n m ne =>
      v.places.coprime (j n).property (j m).property
        (fun e => ne (j.injective (Subtype.ext e))))
  obtain ⟨m, ph, r, ae⟩ := phase v gl graphs flashes hues tax
  obtain ⟨D, d⟩ := b.separates
  obtain ⟨C, c, ι, strong, pres⟩ := B.exists_ec_of b.ordinary d
  have := c.valid
  have matchd : ι.Matches B.P C.P t.uses :=
    ⟨strong, v.places, C.valid_P.mono (subset_univ _), fun _ => pres.place _ _⟩
  have full := TapeAPI.full_map matchd ht
  have ph' := PhaseAPI.phase_map matchd ph
  have r' : (m.extend ι C.P).retained = t.uses := r
  obtain ⟨α, s, pt⟩ := step C (m.extend ι C.P) (r'.symm ▸ hcof) full _ ph'
  refine ⟨α, s, fun v hv => ?_⟩
  obtain ⟨unr, conj⟩ := pt v (r'.symm ▸ hv)

  refine ⟨unr, ?_⟩
  let z := α (v.loc.galMap (AbsGal.aFrob _))
  have hmp := EvalMPAPI.eval_mp ι (matchd.eq hv)
  have event : ∀ᵐ e ∂(B.P.place v.p).law, IsConj (m.h _ e) z := by
    have meas := (ph.motion.measurable v.p)
      (MeasurableSet.of_discrete (s := {x | IsConj x z}))
    rw [← hmp.map_eq]
    exact (ae_map_iff hmp.measurable.aemeasurable meas).mpr (.of_forall conj)
  filter_upwards [ae v.p hv, event] with e he hc
  exact he.symm ▸ hc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Ringlet
