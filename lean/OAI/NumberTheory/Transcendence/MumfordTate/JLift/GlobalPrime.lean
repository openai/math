module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.GlobalUnipotent
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.LocalDefs
public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Spec

/-!
# Global lifting at a single prime

Paper 1 §J-lift. At large primes combine:

* the distinguished local inertia lifts at p (here input),
* unipotent lifting away from p,
* central lifting (input).

At the remaining primes, lift after restriction using compactness of
the integral covering group and discreteness of the kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global

open J Groups Arith.Local Matrix Filter Topology

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}
variable {p : Nat.Primes}

variable {K L : IntermediateField ℚ ℂ}

abbrev restrict {P : Type} [Group P] (f : GK K →* P) (h : K ≤ L) : GK L →* P :=
  f.comp (Subgroup.inclusion (GK_antitone h))

abbrev resI (K : IntermediateField ℚ ℂ) {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    localInertia K ι →* GK K :=
  (resK K ι).comp (Subgroup.inclusion inf_le_right)

lemma continuous_resI {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) : Continuous (resI K ι) :=
  (continuous_resK _ _).comp (continuous_subtype_val.subtype_mk _)

lemma inertiaAt_iff {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ) (g : GK K) :
    g ∈ J.inertiaAt K ι ↔ ∃ x, resI K ι x = g := by
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨⟨x,hx,show resQ ι x ∈ GK K by rw [e]; exact g.prop⟩,Subtype.ext e⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,x.prop.1,rfl⟩

lemma resQ_conj {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' : qbar →+* Qpbar ℓ} (h : GQp ℓ) (σ : GQ)
    (he : ∀ y, h (ι y) = ι' (σ y)) (g : GQp ℓ) :
    σ * resQ ι g * σ⁻¹ = resQ ι' (h * g * h⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext1 x
  apply ι'.injective
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,resQ_apply, ← he, ← he, resQ_apply]
  simp [AlgEquiv.mul_apply]

def Away (ρ : GK K →* GL n ℚ_[p]) : Prop :=
  ∀ {ℓ : Nat.Primes}, p ≠ ℓ → ∀ ι : qbar →+* Qpbar ℓ,
    ∀ g ∈ J.inertiaAt K ι, IsUnip (ρ g)

def Unram (ρ : GK K →* GL n ℚ_[p]) (b : ℕ) : Prop :=
  ∀ {ℓ : Nat.Primes}, p ≠ ℓ → b < ℓ.val → ∀ ι : qbar →+* Qpbar ℓ,
    ∀ g ∈ J.inertiaAt K ι, ρ g = 1

variable {ρ : GK K →* GL n ℚ_[p]} {b : ℕ}

lemma away_restrict (u : Away ρ) (h : K ≤ L) : Away (restrict ρ h) :=
  fun e ι _ hg => u e ι _ hg

lemma unram_restrict (u : Unram ρ b) (h : K ≤ L) : Unram (restrict ρ h) b :=
  fun e eb ι _ hg => u e eb ι _ hg

lemma lift_unram {r} (hc : c.Good) (u : Unram ρ b) (lift : GlobalLift c ρ r)
    (away : Away r) : Unram r b :=
  fun e eb ι g hg => unique_unip hc ⟨lift.mem g,
    (lift.projects g).trans (u e eb ι g hg)⟩
    (hc.isHom_Qp p).one_Z (away e ι g hg) isUnip_one

/-! ## Arithmetic glue for large p -/

open Arith

def UnramField (K : IntermediateField ℚ ℂ) (p : Nat.Primes) : Prop :=
  ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι

/-- A local prescription at p can be realized exactly for the global lift.
The agreement guaranteed by Works is after restriction to L, but for p
already holds on inertia since L is unramified there. -/
lemma glue_prime [StructureTheory] (h : K ≤ L) (W : CentralLift.Works K L (c.Z ℂ).ncard)
    (hg : c.ModGood p) (un : UnramField L p) (hc : Continuous ρ)
    (hs : ∀ g, ρ g ∈ rationalize p '' c.star ℤ_[p]) (hu : Away ρ) (hb : Unram ρ b)
    {s} (cs : Compatible c ρ s) :
    ∃ r, GlobalLift c ρ r ∧ Matches r s ∧ Away (restrict r h) := by
  have good := hg.good
  have qh := good.isHom_Qp p
  let R (ℓ : Nat.Primes) := ∀ ι : qbar →+* Qpbar ℓ, localInertia K ι →* GL (Fin c.m) ℚ_[p]
  have ex (ℓ : Nat.Primes) : ∃ t : R ℓ, (∀ ι, Continuous (t ι)) ∧
      (∀ ι g, t ι g ∈ c.fiber (ρ (resI K ι g))) ∧
      (p ≠ ℓ → ∀ ι g, IsUnip (t ι g)) ∧ (ℓ = p → HEq t s) := by
    by_cases e : p = ℓ
    · subst ℓ
      exact ⟨s,cs.continuous,fun ι g => ⟨cs.mem ι g,cs.projects ι g⟩,
        fun ne => (ne rfl).elim,fun _ => HEq.rfl⟩
    choose t tc pro using fun ι : qbar →+* Qpbar ℓ =>
      unipotent_lifting hg (ρ.comp (resI K ι)) (hc.comp (continuous_resI ι))
        (fun g => hs _) (fun g => hu e ι _ ((inertiaAt_iff _ _).mpr ⟨g,rfl⟩))
    exact ⟨t,tc,fun ι g => (pro ι g).1,fun _ ι g => (pro ι g).2,fun he => (e he.symm).elim⟩
  choose t tc tf tu te using ex
  have tp : t p = s := eq_of_heq (te p rfl)
  have equiv (ℓ : Nat.Primes) {ι ι' : qbar →+* Qpbar ℓ} (a : GQp ℓ) (σ : GK K)
      (x) (g : localInertia K ι) (g' : localInertia K ι')
      (he : ∀ y, a (ι y) = ι' ((σ : GQ) y))
      (hx : x ∈ c.fiber (ρ σ)) (he' : a * g.val * a⁻¹ = g'.val) :
      x * t ℓ ι g * x⁻¹ = t ℓ ι' g' := by
    by_cases e : p = ℓ
    · subst ℓ; rw [tp]; exact cs.equivariant a σ x hx.1 g g' he hx.2 he'
    refine unique_unip good
      (qh.mul_fiber (qh.mul_fiber hx (tf ℓ ι g)) (qh.inv_fiber hx)) ?_
      (conj_unip _ (tu ℓ e ι g)) (tu ℓ e ι' g')
    have conj : σ * resI K ι g * σ⁻¹ = resI K ι' g' :=
      Subtype.ext ((resQ_conj a _ he _).trans (congrArg (resQ ι') he'))
    rw [← map_inv, ← map_mul, ← map_mul, conj]
    exact tf ..

  let H := c.H.group ℚ_[p]
  have src_eq : (H : Set _) = c.H.pts ℚ_[p] := Set.ext fun _ => qh.source.mem
  let q := (G.group ℚ_[p]).subtype.comp qh.hom
  let T : CentralLift.Report K H := fun {ℓ} [f : Fact ℓ.Prime] ι =>
    (t ⟨ℓ,f.out⟩ ι).codRestrict H (fun g => c.H.pts_subset (tf ⟨ℓ,f.out⟩ ι g).1)
  have comp : CentralLift.Compatible q ρ T := by
    refine ⟨fun {ℓ} f ι => (tc ⟨ℓ,f.out⟩ ι).subtype_mk _,
      fun {ℓ} f ι g => (tf ⟨ℓ,f.out⟩ ι g).2, ?_, ?_⟩
    · intro ℓ f ι ι' a σ x g g' he hq he'
      exact Subtype.ext (equiv ⟨ℓ,f.out⟩ a σ x.val g g' he ⟨qh.source.mem.mp x.prop,hq⟩ he')
    · filter_upwards [eventually_gt_atTop p.val,eventually_gt_atTop b] with ℓ hp hb' f ι g
      let l : Nat.Primes := ⟨ℓ,f.out⟩
      have ne : p ≠ l := fun e => hp.ne (congrArg Subtype.val e)
      refine Subtype.ext (unique_unip good ?_ qh.one_Z (tu l ne ι g) isUnip_one)
      simpa only [hb ne hb' ι _ ((inertiaAt_iff _ _).mpr ⟨g,rfl⟩)] using! tf l ι g

  have cq : Continuous q :=
    (qh.continuousOn_q.mono src_eq.subset).domRestrict
  have ker {x : H} (hx : x ∈ q.ker) : x.val ∈ c.Z ℚ_[p] := ⟨qh.source.mem.mp x.prop,hx⟩
  have finite : Finite q.ker :=
    Set.Finite.to_subtype ((finite_Z good p).preimage Subtype.val_injective.injOn |>.subset
      (fun _ => ker))
  have central : q.ker ≤ Subgroup.center H :=
    fun _ hx => Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (central_Z good (ker hx) (qh.source.mem.mp y.prop)).symm
  have ran : ρ.range ≤ q.range := by
    rintro _ ⟨g,rfl⟩
    obtain ⟨x,hx,e⟩ := hs g
    obtain ⟨y,hy⟩ := star_rat good hx
    exact ⟨⟨_, c.H.pts_subset hy.1⟩, hy.2.trans e⟩
  have : SigmaCompactSpace (GL (Fin c.m) ℚ_[p]) :=
    have : SigmaCompactSpace (Matrix (Fin c.m) (Fin c.m) ℚ_[p]) :=
      inferInstanceAs (SigmaCompactSpace (Fin c.m → Fin c.m → ℚ_[p]))
    have : SigmaCompactSpace (Matrix (Fin c.m) (Fin c.m) ℚ_[p])ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
    Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  have : SigmaCompactSpace H :=
    IsClosed.sigmaCompactSpace (s := SetLike.coe H) (src_eq.symm ▸ c.H.isClosed_pts)
  obtain ⟨r,cr,qr,mr⟩ := W q ρ cq hc finite central
    (fun _ hx => Subtype.ext (pow_Z good (ker hx))) ran T comp
  refine ⟨H.subtype.comp r, ⟨cr.subtype_val,fun g => qh.source.mem.mp (r g).prop,qr⟩, ?_, ?_⟩
  · intro ι g
    rw [←tp]
    exact congrArg Subtype.val (mr ι g (un ι g.prop.1))
  · intro ℓ ne ι σ hσ
    obtain ⟨x,rfl⟩ := (inertiaAt_iff _ _).mp hσ
    let g : localInertia K ι := ⟨x,x.prop.1,localGal_antitone _ h x.prop.2⟩
    change IsUnip (r (resK K ι ⟨g,g.prop.2⟩)).val
    rw [mr ι g x.prop.2]
    exact tu ℓ ne ι g

/-! ## Integral lifts -/

abbrev rat (f : GK K →* GL n ℤ_[p]) : GK K →* GL n ℚ_[p] :=
  (rationalize p).comp f

structure IntLift (c : Cover G) (φ : GK K →* GL n ℤ_[p])
    (r : GK K →* GL (Fin c.m) ℤ_[p]) : Prop where
  continuous : Continuous r
  mem (g) : r g ∈ c.fiber (φ g)

variable {φ : GK K →* GL n ℤ_[p]} {r : GK K →* GL (Fin c.m) ℤ_[p]}

lemma IntLift.globalLift (h : IntLift c φ r) (good : c.Good) :
    GlobalLift c (rat φ) (rat r) := by
  have fiber (g) : rat r g ∈ c.fiber (rat φ g) :=
    (good.isHom_Zp _).map_fiber _ (h.mem g)
  exact ⟨(openEmbedding_rationalize p).continuous.comp h.continuous,
    fun g => (fiber g).1, fun g => (fiber g).2⟩

lemma IntLift.base (h : IntLift c φ r) (le : K ≤ L) :
    IntLift c (restrict φ le) (restrict r le) :=
  ⟨h.continuous.comp (continuous_subtype_val.subtype_mk _), fun _ => h.mem _⟩

lemma integralize {s} (hg : c.ModGood p) (lift : GlobalLift c (rat φ) s) :
    ∃ r, IntLift c φ r ∧ rat r = s := by
  choose f hf ef using fun g =>
    integral_lift hg (x := φ g) ⟨lift.mem g,lift.projects g⟩
  have e := openEmbedding_rationalize (n := Fin c.m) p
  have cf : Continuous f := e.isEmbedding.continuous_iff.mpr
    (lift.continuous.congr (fun g => (ef g).symm))
  exact ⟨MonoidHom.mk' f (fun _ _ => e.injective (by rw [ef,map_mul,map_mul,ef,ef])),
    ⟨cf,hf⟩, MonoidHom.ext ef⟩

lemma eventually_trivial [StructureTheory] (good : c.Good) (p : Nat.Primes) :
    ∀ᶠ z in 𝓝 1, z ∈ c.Z ℤ_[p] → z = 1 := by
  have em := openEmbedding_rationalize (n := Fin c.m) p
  filter_upwards [(em.continuous.tendsto 1).eventually
    (by rw [map_one]; exact eventually_unip good p)] with z hz zm
  have m := (good.isHom_Zp p).map_fiber PadicInt.Coe.ringHom zm
  rw [map_one] at m
  apply em.injective
  rw [map_one]
  exact unique_unip good m (good.isHom_Qp p).one_Z (hz m.1 (m.2.symm ▸ isUnip_one)) isUnip_one

/-- After restricting to the range of a deep enough congruence subgroup,
there is a natural continuous lift; its elements are near one and hence
unipotent if so downstairs. -/
lemma small_prime [NumberField K] [StructureTheory] (good : c.Good)
    (hc : Continuous φ) (hs : ∀ g, φ g ∈ c.star ℤ_[p]) (hu : Away (rat φ)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (e : K ≤ L), ∃ r,
      IntLift c (restrict φ e) r ∧ Away (rat r) := by
  have hom := good.isHom_Zp p
  let H := c.H.group ℤ_[p]
  have eq : SetLike.coe H = c.H.pts ℤ_[p] := Set.ext fun _ => hom.source.mem
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (eq.symm ▸ c.H.isCompact_pts)
  let q := (G.group ℤ_[p]).subtype.comp hom.hom
  have cq : Continuous q := (hom.continuousOn_q.mono eq.subset).domRestrict
  have ran (g) : φ g ∈ q.range := by
    obtain ⟨y,h,e⟩ := hs g
    exact ⟨⟨_, c.H.pts_subset h⟩,e⟩

  have un : ∀ᶠ y in 𝓝 (1 : GL (Fin c.m) ℤ_[p]), rationalize p y ∈ c.H.pts ℚ_[p] →
      IsUnip (c.q (rationalize p y)) → IsUnip (rationalize p y) :=
    ((openEmbedding_rationalize p).continuous.tendsto _).eventually
      (by rw [map_one]; exact eventually_unip good p)
  obtain ⟨m,-,hm⟩ := (depth_basis p _).mem_iff.mp ((eventually_trivial good p).and un)
  let U := (depth p _ m).comap H.subtype
  have op : IsOpen (SetLike.coe U) := (depth_isOpen ..).preimage continuous_subtype_val
  have : CompactSpace U := isCompact_iff_compactSpace.mp
    (U.isClosed_of_isOpen op).isCompact
  let f := q.comp U.subtype
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro x e
    exact Subtype.ext (Subtype.ext ((hm x.prop).1 ⟨hom.source.mem.mp x.val.prop,e⟩))
  have em : IsClosedEmbedding f :=
    Continuous.isClosedEmbedding (cq.comp continuous_subtype_val) inj
  have near : ∀ᶠ g in 𝓝 1, φ g ∈ f.range := by
    have g := germ_range q cq (op.mem_nhds U.one_mem)
    filter_upwards [(hc.tendsto 1).eventually (by rw [map_one]; exact g)] with σ near
    obtain ⟨x,hx,e⟩ := near (ran σ)
    exact ⟨⟨x,hx⟩,e⟩
  obtain ⟨L,hL,-,e,he⟩ := exists_galois_GK_subset' K near
  choose x hx using fun g => (show ∃ y, f y = restrict φ e g from he g)
  have cx : Continuous x := em.isEmbedding.continuous_iff.mpr
    ((show Continuous (restrict φ e) from hc.comp (continuous_subtype_val.subtype_mk _)).congr
      (fun g => (hx g).symm))
  let r := (H.subtype.comp U.subtype).comp
    (MonoidHom.mk' x (fun _ _ => inj (by rw [hx,map_mul,map_mul,hx,hx])))
  have lift : IntLift c (restrict φ e) r :=
    ⟨cx.subtype_val.subtype_val, fun g => ⟨hom.source.mem.mp (x g).val.prop,hx g⟩⟩
  refine ⟨L,hL,e,r,lift,?_⟩
  have ratlift := lift.globalLift good
  intro ℓ ne ι g hg
  exact (hm (x g).prop).2 (ratlift.mem g)
    ((ratlift.projects g).symm ▸ away_restrict hu e ne ι g hg)

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Global
