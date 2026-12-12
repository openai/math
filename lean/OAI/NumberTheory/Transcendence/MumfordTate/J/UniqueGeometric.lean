module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueTransport
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Supply
public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueSupply
import OAI.NumberTheory.Transcendence.Arith.Relative
import OAI.NumberTheory.Transcendence.MumfordTate.J.AdelicExpression

/-! # Characterization for geometric systems

* The adelic representation exists even without choosing a stable
  lattice.
* After passing to a finite extension we may work directly in these
  coordinates with an exact adelic image description.
* Deduce characterization by matching the image over the connected
  monodromy field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Effective Arith.Local Topology
open scoped Adeles

variable {n : Type} [DecidableEq n] [Fintype n]
    {K F : IntermediateField ℚ ℂ} {X : Sys K n}

structure RealizesAdeles (X : Sys K n) (r : GK K →* GL n AF) : Prop where
  continuous : Continuous r
  eval (p σ) : afFiberGL p (r σ) = X.rho p σ

lemma exists_realizesAdeles (hx : Integralizable (E.et X).T) :
    ∃ r, RealizesAdeles X r := by
  obtain ⟨ρ,b,hc,hb⟩ := hx
  let B := GeneralLinearGroup.map (algebraMap ℚ AF) b
  refine ⟨(MulAut.conj B).toMonoidHom.comp (adelicRep ρ),
    (continuous_const.mul (openEmbedding_af.continuous.comp hc)).mul continuous_const,
    fun p σ => ?_⟩
  have : afFiberGL p B = GeneralLinearGroup.map (algebraMap ℚ ℂ) b :=
    congrArg (fun f => GeneralLinearGroup.map f b)
      (show (afFiber p).toRingHom.comp (algebraMap ℚ AF) = _ by ext x; exact (afFiber p).commutes x)
  change afFiberGL p (B * _ * B⁻¹) = _
  rw [map_mul,map_mul,map_inv,this]
  exact (hb p σ).symm

variable {r : GK K →* GL n AF}

lemma RealizesAdeles.eval_adic (h : RealizesAdeles X r) (p σ) :
    GeneralLinearGroup.map (afEval p).toRingHom (r σ) = X.rhoAdic p σ :=
  (X.rhoAdic_eq_of_map (h.eval p σ)).symm

lemma RealizesAdeles.base (h : RealizesAdeles X r) (hle : K ≤ F) :
    RealizesAdeles (X.base hle) (r.comp (Subgroup.inclusion (GK_antitone hle))) :=
  ⟨h.continuous.comp (continuous_subtype_val.subtype_mk _), fun p _ => h.eval p _⟩

lemma RealizesAdeles.exists_stable [NumberField K] (h : RealizesAdeles X r) :
    ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧
      ∃ hle : K ≤ F, StableOverBase (X.base hle) := by
  obtain ⟨F,hF,hle,e⟩ := exists_GKrel_eq (toAf.range.comap r)
    (openEmbedding_toAf.isOpen_range.preimage h.continuous)
  refine ⟨F,hF,hle,fun p σ => ?_⟩
  let τ := Subgroup.inclusion (GK_antitone hle) σ
  obtain ⟨x,hx⟩ := show τ ∈ toAf.range.comap r from e ▸ σ.prop
  exact ⟨x p, (eval_toAf p x).symm.trans ((congrArg _ hx).trans (h.eval_adic p τ))⟩

variable {geo : GeoPred} {seed : SysData} [NumberField K]

lemma correct_extension
    (d : PackageInput geo seed) (j : Package geo seed)
    (hx : geo K X) (h : RealizesAdeles X r) :
    ∃ (F : IntermediateField ℚ ℂ), NumberField F ∧
      ∃ (hle : K ≤ F) (ρ : GK F →* GL n ZHat) (w : Report n),
        Correct (X.mt RI.hod) (fun t => X.T (.hod (t,1))) ρ w ∧
        adelicRep ρ = r.comp (Subgroup.inclusion (GK_antitone hle)) := by
  obtain ⟨L,hL,hl,hs⟩ := h.exists_stable
  have hy := d.closed.base hx hl
  have hd := (j.result _ hy).description 1
  rw [framed_one] at hd
  obtain ⟨w,ρ,e,hw⟩ := hd hs.stable
  refine ⟨_, (d.comparison _ hy).components.numberField,
    hl.trans (X.base hl).le_componentField, ρ, w, hw, MonoidHom.ext fun σ => joint_af.gl ?_⟩
  exact fun p => (e p σ).symm.trans (h.eval_adic p _).symm

lemma PackageInput.realizesAdeles (d : PackageInput geo seed) (hx : geo K X) :
    ∃ r, RealizesAdeles X r :=
  exists_realizesAdeles (d.etOrbit.integralizable (E.etGeo_et hx))

omit [NumberField K] in
lemma range_restrict_comm {Y : Type*} [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [T2Space Y] {f : GK K →* Y}
    (hf : Continuous f) [NumberField F] (hle : K ≤ F) :
    f.range.Commensurable (f.comp (Subgroup.inclusion (GK_antitone hle))).range := by
  apply (comm_germ (isCompact_range hf) (isCompact_range
    (hf.comp (continuous_subtype_val.subtype_mk _)))).mpr
  filter_upwards [germ_range f hf ((@isOpen_GKrel K F _).mem_nhds (one_mem _))] with y hy
  exact ⟨fun h => by obtain ⟨σ,hσ,e⟩ := hy h; exact ⟨⟨_,hσ⟩,e⟩,
    fun ⟨_,e⟩ => ⟨_,e⟩⟩

variable [AdelicUniqueness]

lemma Correct.characterization {H : Subgroup (GL n ℂ)} {μ : ℂˣ → GL n ℂ}
    {ρ : GK F →* GL n ZHat} {w : Report n} (c : Correct H μ ρ w)
    {Γ : Subgroup (GL n AF)} (hc : IsCompact (SetLike.coe Γ))
    (h : Γ.Commensurable (adelicRep ρ).range)
    (hle : SetLike.coe Γ ⊆ modelPoints ℚ (SetLike.coe H) AF) :
    AdelicCharacterization H μ Γ := by
  obtain rfl : w.G.group ℂ = H :=
    SetLike.coe_injective (c.good.downstairs.isGroup.coe.trans c.target)
  apply characterization_of_match c.max_cover _ hc hle
  obtain ⟨U,o,k,m⟩ := c.adelic.match_cover c.good
  exact ⟨U,o,k,h.trans m⟩

theorem intrinsic (d : PackageInput geo seed) (j : Package geo seed)
    (hx : geo K X) : Intrinsic X := by
  have g := (d.comparison X hx).components
  let := g.numberField
  have hy := d.closed.base hx X.le_componentField
  obtain ⟨r,hr⟩ := d.realizesAdeles hy
  obtain ⟨L,hL,hl,ρ,w,c,e⟩ := correct_extension d j hy hr
  have hm (σ) : r σ ∈ modelPoints ℚ (SetLike.coe (X.mt RI.hod)) AF := by
    apply modelPoints.mem_of_forall (g := afFiber) (fun h => afFiber_joint h)
    intro p
    apply subset_modelPoints
    change afFiberGL p _ ∈ X.mt RI.hod
    rw [hr.eval]
    exact (g.kernel p _).mpr σ.prop
  have a := c.characterization (isCompact_range hr.continuous)
    (e.symm ▸ range_restrict_comm hr.continuous hl) (Set.range_subset_iff.mpr hm)
  refine ⟨?_,r,hr.continuous,hm,fun σ p => hr.eval_adic p σ,a⟩
  refine Iff.trans ?_ a.open_iff
  have e' (x : GL n AF) :
      (∃ σ, ∀ p, GeneralLinearGroup.map (afEval p).toRingHom x =
        (X.base X.le_componentField).rhoAdic p σ) ↔ x ∈ r.range :=
    exists_congr fun σ => ⟨fun h => joint_af.gl fun p => (hr.eval_adic p σ).trans (h p).symm,
      fun h => h ▸ (fun p => hr.eval_adic p σ)⟩
  simp_rw [IntrinsicOpen,e']
  rfl

theorem IntrinsicSupply.assemblyStep
    (d : PackageSupply) (j : PackageTheorem) : IntrinsicSupply := by
  intro pp _ _ _ _ _ _ X
  exact intrinsic (d pp) (j _ _ (d pp))

end OAI.NumberTheory.Transcendence.MumfordTate.J
