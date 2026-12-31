module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Craft
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.FromFactory
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Matchmaker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
public import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.ElevatorGeometry.Geometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSC.SC
public import OAI.ArithmeticGeometry.Langlands.RedBounds
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.SkySupply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy

/-! # Returning to a primal Atlas -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith GaloisReciprocity

open FundamentalCurve Mixed LieQuotient ZpMatRep

section Price

variable {R Q : Arith} [Ambient R] [Ambient Q]
    {s : Spindle R} {K : Sky} {k : Seat Q K} {r : Reversal R Q}
    {F : GField} {f : K.G →ₜ* F.G} {away : Set R.Place}

private theorem pull (inj : Function.Injective f)
    (a b x : ℝ) (g : K.G) :
    (Profile.colored a b {f g} x).pull f =
      Profile.bar a b (measurableSet_singleton g) x := by
  ext z
  rw [Profile.pull_apply]
  have hm : TimeGroup.map f z ∈ TimeGroup.rect a b {f g} ↔ z ∈ TimeGroup.rect a b {g} := by
    rw [TimeGroup.mem_rect, TimeGroup.mem_rect, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact and_congr_right fun _ => inj.eq_iff
  by_cases h : z ∈ TimeGroup.rect a b {g}
  · exact (Profile.bar_mem _ _ (hm.mpr h)).trans (Profile.bar_mem _ _ h).symm
  exact (Profile.bar_notMem _ _ (mt hm.mp h)).trans (Profile.bar_notMem _ _ h).symm

private theorem magnetize (same : k.SamePrice r s F f)
    (bij : Function.Bijective f)
    (places : ∀ p, K.good p → ∃ v ∈ away, r.Reflects v (k.P.place p)) :
    Matches (shows s F) away r k f where
  places := places
  price X n one b ok D d := by
    have pos : 0 < X.rank := one ▸ one_pos
    let stamp (g : F.G) (t : ℝ) := Profile.colored b.lo b.hi {g} (d t)
    have h := same.price ok.age n pos
      (fun i : K.G × ℝ => stamp (f i.1) i.2)
      (fun i => D (f i.1) i.2)
    rw [iSup_prod, iSup_prod] at h
    simp only [stamp, pull bij.1] at h
    rw [h]
    let u (g : F.G) := ⨆ t, (Sb.pair _ _).rect (s.slot b.a F (stamp g t)) (D g t)
    change -((s.X b.a).tensor X).d (⨆ g, u (f g)) = -((s.X b.a).tensor X).d (⨆ g, u g)
    rw [bij.2.iSup_comp u]

end Price

/-- Frobenius label input. -/
def LabelRule : Prop :=
  ∀ (F : GField) (p : Nat.Primes), (FinPlace.ratEquiv.symm p).Unram F →
    ∃ v : FinPlace F, v.p = p ∧ v.arFrob ℚ = F.proj (Interp.fr p)

open _root_.Filter

variable [PeriodRings] [RedBounds] [HaveScene]

/- Similar to `Interp.Arsenal`: artin backdrop at a level unramified via RedBounds. -/
/-- Discard a finite set of primes once for all reduction levels. -/
private theorem level_uniform {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    {ℓ : ℕ} [Fact ℓ.Prime] (X : Interp.Input ℓ) :
    ∀ᶠ p in cofinite, ∀ n, (FinPlace.ratEquiv.symm p).Unram (X.ρ.level n) := by
  filter_upwards [X.cofinite, (artin T.K ⊥).eventually_good] with p hp h n
  have bot : (FinPlace.ratEquiv.symm p).Unram (⊥ : GField) := by
    intro v hv
    apply (notMem_ramPrimes _ p).mp ((HaveScene.good_artin T _ p).mp h)
    rw [← FinPlace.p_restrict v (algebraMap ℚ _), hv, FinPlace.p_ratEquiv_symm]
  rw [← bot_sup_eq (a := X.ρ.level n)]
  exact RedBounds.unram_sup_level X.ρ X.geom.isContinuous ⊥ _ n bot (X.good_place hp).2

variable [HaveBase] [Base.HaveDual] [HaveTower] [HaveSC]
  [KilnAPI] [Stem.Matchmaker]

/-- Rotor supply from spindle craft and primal geometry. -/
theorem supply (arith : ∀ B : Base, B.Valid → Ambient B.R ∧ B.R.Full ∧ B.R.Trimmed ∧
      B.R.NeutralTensor)
    (labels : LabelRule) (craft : Craft) : Supply ElevatorGeometry := by
  intro ℓ _ X
  obtain ⟨E, hE⟩ := HaveBase.valid
  obtain ⟨B, hB, r, hr⟩ := E.exists_dual
  have := (arith E hE).1
  obtain ⟨ambient, full, trimmed, tensor⟩ := arith B hB
  obtain ⟨s, away, S, M, C, hs, ha, hm, hc, factory⟩ := craft E X
  refine ⟨E.R, B.R, inferInstance, ambient, r, shows s, away, S, M, C, hm, hc, factory, ?_⟩
  let d : DualSpindle B := ⟨E, r, s⟩
  obtain ⟨T, valid⟩ := HaveTower.valid B
  let := HaveSC.sc T
  obtain ⟨A, link⟩ := Stem.Matchmaker.choose T d ⟨hB, hE, hr, hs⟩
  have := link.valid
  have := link.unit
  let good := {p | p ∈ X.good ∧ E.prime p ∈ away ∧
    ∀ n, (FinPlace.ratEquiv.symm p).Unram (X.ρ.level n)}
  have cof : good ∈ cofinite := inter_mem X.cofinite (ha.and (level_uniform T X))
  obtain ⟨C₀, hC⟩ := eventually_atTop.mp (eventually_skyBound T)
  refine ⟨good, fun _ h => h.1, cof, C₀, ?_⟩
  intro D hD n _
  let F := X.ρ.level n
  let c := Backdrop.artin T F (· ∈ good)
  have : c.Genuine := by
    refine Backdrop.artin_genuine T F _ cof (fun p hp => ?_)
    rw [notMem_ramPrimes]
    rintro v rfl
    exact hp.2.2 n v (FinPlace.restrict_rat v)
  have ha : artin T.K F ≤ c.q := le_refl _
  let f : c.sky.G →ₜ* F.G := toArtin ha
  have bij : Function.Bijective f := toArtin_bijective ..
  have : Finite c.sky.G := Finite.of_injective f bij.1
  refine ⟨c.sky, c.seat A, f.toMonoidHom, ?_, bij.2, inferInstance, hC D hD c,
    ⟨full, trimmed, c.basicEnergy, Backdrop.Valid.seat_valid A, c.exists_peeler A⟩, ?_⟩
  · exact magnetize (link.samePrice c F f (toArtin_proj ha)) bij
      (fun p hp => ⟨_, hp.2.1, hr.prime p⟩)
  · intro p hp
    obtain ⟨v, rfl, e⟩ := labels F p (hp.2.2 n)
    exact ⟨hp, e ▸ (c.isConj_arFrob ha v hp).symm⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
