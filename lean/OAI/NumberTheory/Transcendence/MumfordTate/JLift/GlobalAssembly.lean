module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalExtension
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalNodeTI
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualBase
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
import OAI.NumberTheory.Transcendence.MumfordTate.J.BasicEff
import OAI.NumberTheory.Transcendence.Eff.Galois
import OAI.NumberTheory.Transcendence.Eff.Nonuniform
import OAI.NumberTheory.Transcendence.MumfordTate.J.HodgeGeo
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverGenerate

/-!
# Adelic lift: assembly

Paper 1 §J-lift. Applying the lift theorem to the actual system over
its connected-monodromy field, with the data deduced from geometry.
Here we only need qualitative consequences of the period-input algorithms;
for the usages cf. §J (Adelic/Package).

This gives GlobalLiftTheoryTI; the final assembly links to the geometric
systems are in J/Proofs and JLift/ProofsTI.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global

open J Groups Arith.Local Matrix Effective Filter Topology

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

private lemma maximal_of_cover [MaximalCoverTheory] {ν : ℂˣ → GL n ℂ}
    {μ : Cochar n qbar}
    (hg : Generating G μ)
    (he : ∃ g ∈ G.pts ℂ, ∀ t, ν t = g * (μ.base ℂ).hom t * g⁻¹)
    (hc : c.Good)
    (m : MaxHodgeCover (G.group ℂ) ν ((G.group ℂ).subtype.comp hc.iso.hom)) :
    c.IsMaximal μ := by
  obtain ⟨d,hd,-⟩ := MaximalCoverTheory.exists_maximal hg
  have geo := hd.geo he
  refine ⟨hc, ?_, ?_⟩
  · obtain ⟨u,ru,-,-,hu,-⟩ := geo.maximal.dominates _ m.toHodgeCover
    obtain ⟨_,hl⟩ := hd.lifts
    obtain ⟨f,rf,hf⟩ := hl.gal_lift hd.iso.toIsHom 1
    exact hc.iso.exists_lift (u.comp f) (ru.comp rf) (fun t => (hu _).trans (hf t))
  · intro X _ _ _ _ _ hx p rp s fin l
    obtain ⟨u,ru,-,-,hu,-⟩ := m.dominates _ geo.toHodgeCover
    obtain ⟨f,rf,hf⟩ := (hd.universal hx p rp s fin l).exists
    have rfu : Regular (f.comp u) := rf.comp ru
    have hfu (y) : (p (f.comp u y)).val = c.q y.val := (hf _).trans (hu y)
    exact ⟨_,⟨rfu,hfu⟩,fun g h => DFunLike.coe_injective (eq_of_same_lift p fin
      m.connected.univ_subgroup h.1 rfu (fun y => Subtype.ext ((h.2 y).trans (hfu y).symm))
      1 (by simp))⟩

variable {K : IntermediateField ℚ ℂ} [NumberField K] {X : Sys K n} {ρ : GK K →* GL n ZHat}
variable [EnumQbar] {geo : GeoPred} {seed : SysData} (d : PackageInput geo seed)

include d
private lemma info [ERep n] (hf : Can (finData n)) (hx : geo K X) :
    Can (sysPeriodData geo K X) := by
  have := can_nfData K
  have := (d.algorithm.coverage _ _ X hf).mpr hx
  eff_apply (d.byPeriod.of_made) K n X
  all_goals eff

private lemma adapted (hx : geo K X) (h : ∀ p g, X.rho p g = realize ρ p g) :
    ∃ μ z b, Adapted X μ z ∧ ∀ p : Nat.Primes, b < p.val → UnramifiedAt ρ p := by
  obtain ⟨rep,hf⟩ := exists_rep_finData n
  have hn := can_nfData K
  have := info d hf hx
  have mu : Can (adaptedData K X) := by
    eff_apply (d.geometric.adapted) K n X
    all_goals eff
  have un : Can (galoisData K X) := by
    eff_apply (d.geometric.galois) K n X
    all_goals eff
  obtain ⟨_,ad,-⟩ := can_eFind_iff.mp mu
  obtain ⟨_,u,-⟩ := can_eFind_iff.mp (un.spec ρ |>.spec h).right
  exact ⟨_,_,_,ad,u⟩

variable [RBAlgorithm]

private lemma rb (hx : geo K X) (h : ∀ p g, X.rho p g = realize ρ p g)
    (m : G.pts ℂ = SetLike.coe (X.mt RI.hod)) (mem : ∀ p g, realize ρ p g ∈ G.pts ℂ) :
    ∀ᶠ p in cofinite, RB G ρ p 2 := by
  have e : G.pts ℂ = SetLike.coe (E.piGroup ρ) := by
    rw [m] at mem ⊢
    refine Set.Subset.antisymm ?_ (zSubgroupClosureOver_minimal
      (Set.iUnion_subset fun p => Set.range_subset_iff.mpr (mem p))
      (X.zClosed_mt _) (X.definedOver_mt _))
    suffices SetLike.coe X.group ⊆ SetLike.coe (E.piGroup ρ) from
      Set.Subset.trans (X.mt_le_group _) this
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    rw [← (d.comparison X hx).components.monodromy_closure p, funext (h p)]
    exact zClosure_minimal (Set.range_subset_iff.mpr (E.realize_mem_piGroup _ _)) (E.piGroup_closed _)

  obtain ⟨rep,hf⟩ := exists_rep_finData n
  have hn := can_nfData K
  have := info d hf hx
  have ext : E.SysExtract X ρ 1 1 := fun _ _ => by simp [h]
  have data : Can (getE G) := Can.of_enumerate (by eff) G
  have ans : Can (FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → RB G ρ p 2) := by
    eff_apply RBAlgorithm.rb n G K ρ e 2
    · eff
    · eff
    · eff_apply (d.eAlgorithm) K n X n 1 1 ρ ext eff_body eff_snd eff_snd
      all_goals eff
    · eff
  obtain ⟨_,hr,-⟩ := can_eFind_iff.mp ans
  exact FineBatch.threshold.mpr ⟨_,hr⟩

variable [RatGenMHS] [MaximalCoverTheory]
  [StructureTheory] [GenerationLift] [Arith.CentralLift.Theory]

private lemma apply_lift (loc : LocalTheorem) (u : GeometricInput geo) (hx : geo K X)
    (realizes : ∀ p g, X.rhoAdic p g = rat (localRep ρ p) g)
    {r : Report n} (hr : Correct (X.mt RI.hod) (fun t => X.T (.hod (t,1))) ρ r) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (e : K ≤ L),
      NumberField.IsTotallyComplex L ∧ HasLift r.cover (X.base e).rhoAdic := by
  have cmp := d.comparison X hx
  have h (p g) : X.rho p g = realize ρ p g := by
    rw [← cmp.etale.map_rhoAdic, realizes]
    rfl
  obtain ⟨μ,z,b,ad,un⟩ := adapted d hx h
  have rep := hr.exact_image.rep
  have setup : TameSetup X ρ r.G μ z :=
    ⟨d.deRham X hx,cmp.period,h,rep,ad,hr.target⟩

  -- The adapted cocharacter suffices to certify maximality.
  have he : ∃ g ∈ r.G.pts ℂ, ∀ t, X.T (.hod (t,1)) = g * (μ.base ℂ).hom t * g⁻¹ :=
    hr.target.symm ▸ ad.isMu
  have gen : Generating r.G μ := by
    apply Generating.of_zSubgroupClosureOver _ _ he
    obtain ⟨M, hM⟩ := cmp.mhs
    have e : (fun t => X.T (.hod (t,1))) = M.mu := funext fun t => hM.act _
    rw [hr.target, hM.mt_eq, RatGenMHS.eq, e]
  have heg : r.G.group ℂ = X.mt RI.hod :=
    SetLike.coe_injective (gen.isGroup.coe.trans hr.target)
  have mx := maximal_of_cover gen he hr.good
    ((congrArg (fun H => MaxHodgeCover H _ _) heg).mpr hr.max_cover)
  obtain ⟨ν,nulift⟩ := mx.lifts

  obtain ⟨ac,uni⟩ := u X hx
  have density (L : IntermediateField ℚ ℂ) [NumberField L] (e : K ≤ L) :
      ∀ᶠ p in cofinite, RB r.G (restrict ρ e) p 2 :=
    rb d (d.closed.base hx e) (fun p _ => h p _) hr.target
      (fun p _ => rep.realize_mem p _)
  obtain ⟨L,hL,e,ti,a⟩ := lift realizes loc setup ac uni hr.exact_image
    hr.reduced gen mx nulift un density

  refine ⟨L,hL,e,ti,?_⟩
  have e' : (X.base e).rhoAdic = fun p g => rat (localRep (restrict ρ e) p) g :=
    funext fun p => funext fun _ => realizes p _
  exact e'.symm ▸ a

omit d
public theorem assemblyStepGlobalLiftTheoryTI (loc : LocalTheorem) : GlobalLiftTheoryTI := by
  rintro geo seed pkg u K _ n _ _ X hx r ⟨ρ,h,hr⟩
  let := (pkg.comparison X hx).components.numberField
  exact apply_lift pkg loc u (pkg.closed.base hx X.le_componentField) h hr

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global
