module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Generate
public import OAI.NumberTheory.Transcendence.MumfordTate.J.AdelicExpression
public import OAI.NumberTheory.Transcendence.MumfordTate.J.AdelicNodes
public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.J.ResidualSpec
import OAI.NumberTheory.Transcendence.MumfordTate.J.HodgeGeo
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverGenerate
import OAI.NumberTheory.Transcendence.MumfordTate.J.Integral
import OAI.NumberTheory.Transcendence.MumfordTate.J.BasicEff
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Eff.Quot

/-!
# Adelic algorithm: final deduction

The main calculation takes place over the connected-monodromy field.
Passing to this field is particularly easy since we work with period
input; we just reuse the same period matrix.

* Compute the MT group and maximal cover. Get finite-image and density
  oracles, and local cocharacter compatibility.
* Get large-prime inertia generation and independent appearance.
* Compute congruence coloring.
* Compute rows.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix Effective
open Arith.Local

variable {K : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n} {G : Model n} {ρ : GK K →* GL n ZHat}

/-! ## Integral equations -/

private lemma model_can :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n]
        (S : Set (GL n ℂ)) (_ : ZClosed S) (_ : DefinedOver ℚ S),
      finData n ⟶ₑ glEquations ℚ S ⟶ₑ
      FIND G : Model n, G.pts ℂ = S ∧ G.Reduced) := by
  eff_intro n _ _ _ S hZ hQ _ eqs
  eff_obtain l hl := eqs
  eff_have : getE (GLRelations ℚ S)
  · rw [← hl.1]
    eff
  eff_obtain G hG : FIND G : Model n,
      Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' {p | p ∈ G.eqns}) =
        GLRelations ℚ S
  · eff_search
    · obtain ⟨G,rfl,hG,-⟩ := Model.exists_integral hZ hQ
      exact ⟨G,hG⟩
    all_goals eff
  eff_use G
  · eff
  have he : G.pts ℂ = S := by
    ext x
    rw [hZ.mem_iff_GLRelations hQ, G.mem_pts]
    change _ ↔ GLRelations ℚ S ≤ RingHom.ker (MvPolynomial.aeval (glEntries x))
    rw [← hG, Ideal.span_le, Set.image_subset_iff]
    change _ ↔ ∀ ⦃p⦄, p ∈ G.eqns →
      MvPolynomial.aeval (glEntries x) (MvPolynomial.map (algebraMap ℤ ℚ) p) = 0
    simp only [MvPolynomial.aeval_map_algebraMap]
  exact ⟨he, by rwa [Model.Reduced, he]⟩

/-! ## Representations -/

public lemma StableOverBase.lift (h : StableOverBase X) (het : X.Etale) :
    ∃ ρ : GK K →* GL n ZHat, Continuous ρ ∧ ∀ p σ, X.rho p σ = realize ρ p σ := by
  refine exists_realize_of_local (fun z => X.rho z.1 z.2) het.map_mul fun p => ?_
  choose y hy using h p
  refine ⟨fun σ => (y σ).val, continuous_matrix fun i j => ?_, fun σ => ?_⟩
  · refine continuous_induced_rng.mpr ?_
    change Continuous (fun σ => (rationalize p (y σ)).val i j)
    simp_rw [hy]
    exact (Units.continuous_val.comp (het.continuous_rhoAdic p)).matrix_elem i j
  · change (GeneralLinearGroup.map (stdEmb p) (rationalize p (y σ))).val = _
    rw [hy, het.map_rhoAdic]

public lemma rhoAdic_of_realize (h : ∀ p σ, X.rho p σ = realize ρ p σ) (p σ) :
    X.rhoAdic p σ = rationalize p (localRep ρ p σ) :=
  X.rhoAdic_eq_of_map (h p σ).symm

private lemma model_piGroup (h : IsRep G ρ) (hg : G.IsGroup ℂ) :
    G.pts ℂ = (E.piGroup ρ : Set (GL n ℂ)) := by
  apply Set.Subset.antisymm
  · rw [← h.dense ⟨2,Nat.prime_two⟩]
    exact zClosure_minimal (Set.range_subset_iff.mpr (E.realize_mem_piGroup ρ _))
      (E.piGroup_closed ρ)
  · rw [← hg.coe]
    refine zSubgroupClosureOver_minimal (Set.iUnion_subset fun p => ?_) hg.closed hg.definedOver
    rw [hg.coe, ← h.dense p]
    exact subset_zClosure

/-! ## Getting ready to color -/

variable [TameAlgorithm] [SpreadAlgorithm] [ResidualAlgorithm] [LayerAlgorithm]

private lemma ready_can :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ERep n] (X : Sys K n) (ρ : GK K →* GL n ZHat),
      nfData K ⟶ₑ finData n ⟶ₑ
      INPUT (G : Model n) (μ : Cochar n qbar) (z : GL n qbar)
        (c : Cover G) (μ' : Cochar (Fin c.m) qbar) (u : ℕ),
      ALL (_ : TameSetup X ρ G μ z) (_ : Generating G μ) (_ : c.IsMaximal μ)
        (_ : c.IsLift μ μ') (_ : G.Reduced) (_ : c.H.Reduced)
        (_ : ∀ p : Nat.Primes, u < p.val → UnramifiedAt ρ p),
      jetTask X ⟶ₑ rbTask G ρ ⟶ₑ
      FIND t : ℕ × ℕ, Ready c ρ t.1 t.2) := by
  eff_intro K _ n _ _ _ X ρ _ _ G μ z c μ' u hs hg hc hl hrd hru hu jet rb
  have hh := hg.lift hc.toGood hl
  eff_obtain a ha := SpreadAlgorithm.can n G c μ μ' hc.toGood hrd hru hg hh
  iterate 5 eff
  eff_obtain m hm := TameAlgorithm.large K n X ρ G μ z c μ' hs hc.toGood hl
  iterate 8 eff
  eff_obtain r hr := ResidualAlgorithm.gen n G μ c μ' hg hc hl
  iterate 5 eff
  eff_obtain t ht := LayerAlgorithm.can n G μ hg
  iterate 3 eff
  eff_obtain i hi := rb 2
  · eff
  eff_obtain j hj := rb t.2.1
  · eff
  let b := a + m + r + t.2.2 + i + j + u
  eff_use (t.1,b)
  · eff
  have sp := ha b (by unfold b; omega)
  refine ⟨hc.toGood, hs.rep, fun p => ?_, sp, fun p hp => ?_, fun p hp => ?_⟩
  · have := ht.local_result hs.rep (TameAlgorithm.ht hs) p
    exact ⟨this.1,this.2.1⟩
  · exact hu p (lt_of_le_of_lt (show u ≤ b by unfold b; omega) hp)
  · change b < _ at hp
    have hgood := sp.mod_good p hp
    unfold b at hp
    obtain ⟨hlg, hta⟩ := hm p (by omega) hgood.iso
    exact ht.inertia_result (by omega) hs.rep hlg
      (hr ρ p (by omega) hs.rep hgood hta (hi p (by omega))) (hj p (by omega))

/-! ## Algorithm over connected-monodromy field -/

variable [RatGenMHS] [MaximalCoverAlgorithm] [RBAlgorithm]
variable [GlobalAlgorithm] [RowsAlgorithm]
variable {geo : GeoPred} {seed : SysData}

private lemma connected (d : PackageInput geo seed) :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K]
      (n : Type) [DecidableEq n] [Fintype n] [ERep n]
      (X : Sys K n) (_ : X.group = X.mt RI.hod)
      (ρ : GK K →* GL n ZHat) (_ : Continuous ρ)
      (_ : ∀ p σ, X.rho p σ = realize ρ p σ),
      nfData K ⟶ₑ finData n ⟶ₑ sysPeriodData geo K X ⟶ₑ
      FIND r, Correct (X.mt RI.hod) (fun t => X.T (.hod (t,1))) ρ r) := by
  eff_intro K _ n _ _ _ X hconn ρ hcont hρ _ _ inp
  eff_obtain hx := inp
  have cmp := d.comparison X hx
  -- the downstairs group
  eff_obtain G hG := model_can n _ (X.zClosed_mt RI.hod) (X.definedOver_mt _)
  · eff
  · eff_apply (d.byPeriod.answers) K n X eff_fst eff_snd eff_fst
    all_goals eff
  have hr : IsRep G ρ := ⟨hcont,fun p => by
    rw [hG.1, ← hconn, ← cmp.components.monodromy_closure p, ← funext (hρ p)]⟩
  eff_obtain wz had := (d.geometric.adapted) K n X
  iterate 3 eff
  let μ := wz.1
  have he : ∃ g ∈ G.pts ℂ, ∀ t, X.T (.hod (t,1)) = g * (μ.base ℂ).hom t * g⁻¹ :=
    hG.1.symm ▸ had.isMu
  have hg : Generating G μ := by
    apply Generating.of_zSubgroupClosureOver _ _ he
    obtain ⟨M, hM⟩ := cmp.mhs
    have e : (fun t => X.T (.hod (t,1))) = M.mu := funext fun t => hM.act _
    rw [hG.1, hM.mt_eq, RatGenMHS.eq, e]
  -- the maximal cover
  eff_obtain c (cov) := MaximalCoverAlgorithm.can n G μ hg
  iterate 3 eff
  eff_have : getE c
  · eff_apply cov eff_fst
  eff_obtain ν hc := cov eff_snd
  -- the exceptional set and slope dimension
  eff_have ga := (d.geometric.galois) K n X ρ hρ
  iterate 3 eff
  eff_obtain u hu := ga eff_snd
  have hs : TameSetup X ρ G μ wz.2 :=
    ⟨d.deRham X hx, cmp.period, hρ, hr, had, hG.1⟩
  eff_obtain t ht := ready_can K n X ρ G μ wz.2 c ν u hs hg hc.1 hc.2.1 hG.2 hc.2.2 hu
  iterate 8 eff
  · eff_apply (d.geometric.jet) K n X
    all_goals eff
  · have hex : E.SysExtract X ρ 1 1 := by
      intro p σ
      simp [hρ]
    eff_apply RBAlgorithm.rb n G K ρ (model_piGroup hr hg.isGroup)
    · eff
    · eff
    · eff_apply (d.eAlgorithm) K n X n 1 1 ρ hex eff_body eff_snd eff_snd
      all_goals eff
  -- global coloring
  eff_obtain P hp := GlobalAlgorithm.can n G c t.2 ht.good ht.spreadAt.mod_good
  iterate 4 eff
  have hv : P.Valid t.2 ρ := by
    refine hp ρ hr ?_ ?_ ht.generated
    · obtain ⟨φ,hφ⟩ := d.frobenius
      exact orbitAgreement_of_system hg.toGood (by rw [hconn,hG.1]) hρ (hφ X hx)
    · have h : Filter.Tendsto (fun p : Nat.Primes => p.val) Filter.cofinite Filter.atTop := by
        rw [← Nat.cofinite_eq_atTop]
        exact Subtype.val_injective.tendsto_cofinite
      exact (h.eventually (Filter.eventually_gt_atTop t.2)).mono ht.unram
  -- rows
  eff_obtain z hz := RowsAlgorithm.can n G c t.1 t.2 P K ρ ht hv
  iterate 6 eff
  · eff_apply ga eff_fst
  eff_use ⟨G,c,t.2,z.1,z.2⟩
  · eff_change getE G ∧ₑ getE c ∧ₑ getE t.2 ∧ₑ getE z.1 ∧ₑ getE z.2
    eff
  · have hq := (hc.1.geo he).maximal
    have heg : G.group ℂ = X.mt RI.hod :=
      SetLike.coe_injective (hg.isGroup.coe.trans hG.1)
    have hq' : MaxHodgeCover (X.mt RI.hod) _ _ :=
      (congrArg (fun H => MaxHodgeCover H _ _) heg).mp hq
    exact ⟨hG.1, ⟨hG.2,hc.2.2⟩, ht.good, hq', hz.1, hz.2.1,
      hz.2.2.trans hq'.hodgeMaximal_iff.symm⟩

/-! ## Original field -/

private lemma period (d : PackageInput geo seed) : FromPeriod geo := by
  eff_intro K _ n _ _ _ X _ _ inp
  eff_have comp := (d.geometric.components) K n X
  iterate 3 eff
  eff_split
  · eff_apply comp
  eff_intro hs
  eff_obtain hx (mat) := inp
  have cmp := (d.comparison X hx).components
  let := cmp.numberField
  let Y := X.base X.le_componentField
  have hy := d.closed.base hx X.le_componentField
  have cmp' := d.comparison Y hy
  have conn : Y.group = Y.mt RI.hod := by
    apply le_antisymm _ (Y.mt_le_group _)
    change (Y.group : Set (GL n ℂ)) ⊆ _
    let p : Nat.Primes := ⟨2,Nat.prime_two⟩
    rw [← cmp'.components.monodromy_closure p]
    refine zClosure_minimal (Set.range_subset_iff.mpr fun σ => ?_) (Y.zClosed_mt _)
    exact (cmp.kernel p (Subgroup.inclusion (GK_antitone X.le_componentField) σ)).mpr σ.prop
  obtain ⟨ρ,hc,hρ⟩ := StableOverBase.lift hs cmp'.etale
  eff_obtain r hr := (connected d) _ n Y conn ρ hc hρ
  · eff_apply comp eff_fst
  · eff
  · eff_split
    · eff_apply mat
    · exact hy
  eff_use r
  · eff
  · exact ⟨ρ,rhoAdic_of_realize hρ,hr⟩

public theorem PackageTheorem.assemblyStep [EnumQbar] :
    PackageTheorem :=
  fun _ _ d => (period d).package d

end OAI.NumberTheory.Transcendence.MumfordTate.J
