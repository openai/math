module

public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.CurvePackage
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveCoordinates
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Lefschetz.SNCChart
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Shared.AffineDimension

/-!
# Modular curve package

Combines the function-algebra and uniformization results
with a smooth projective compactification.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic
open UpperHalfPlane CongruenceSubgroup MatrixGroups
open Filter Topology Set
open scoped ComplexConjugate

namespace Package

variable (N : ℕ) [NeZero N] [Weighted]

/-! ## The smooth affine curve -/

local instance ftAff : Algebra.FiniteType ℚ (Aff N) := by
  let : Algebra (Polynomial ℚ) (Aff N) := (Polynomial.aeval (jAff N)).toRingHom.toAlgebra
  exact Algebra.FiniteType.trans (S := Polynomial ℚ) inferInstance (j_finite N).finiteType

open scoped ENat

lemma dim_aff : ringKrullDim (Aff N) = 1 := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Aff N)
  let e := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
  let g := (Polynomial.aeval (jAff N)).comp e.toAlgHom
  have hf : g.Finite := (j_finite N).comp (.of_surjective _ e.surjective)
  simpa using (AffineDimension.dimension_of_normalization m 1 g
    ((aeval_jAff_injective N).comp e.injective) (RingHom.Finite.to_isIntegral hf)).2

lemma dedekind : IsDedekindDomain (Aff N) := by
  have : Ring.KrullDimLE 1 (Aff N) := Ring.krullDimLE_iff.mpr (by simp [dim_aff])
  have := Algebra.FiniteType.isNoetherianRing ℚ (Aff N)
  have : Ring.DimensionLEOne (Aff N) := ⟨fun h p => p.isMaximal_of_ne_bot h⟩
  have : IsDedekindRing (Aff N) := ⟨⟩
  exact ⟨⟩

abbrev Y : SchFT ℚ := SFT.aff ℚ (Aff N)

local instance smoothY : Smooth (Y N).π := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  have := (Y N).sft
  have := dedekind N
  intro x
  exact Scheme.Hom.smoothAt_iff_regular.mpr
    (IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (CommRingCat.of (Aff N)) x).symm.commRingCatIsoToRingEquiv)

lemma dimY (x) : (Y N).π.rdim x = 1 := by
  have h := ((Y N).π.smoothAt x).rdim_eq_of_irreducible.trans
    ((topologicalKrullDim_sp _).trans (dim_aff N))
  exact_mod_cast h

def u (z : ℍ) : (Y N).pt Qc :=
  ⟨Sp.pt (char N z).toRingHom, Sp.ptEquiv.injective (Subsingleton.elim _ _)⟩

lemma u_surjective : Function.Surjective (u N) := by
  intro x
  obtain ⟨z, hz⟩ := char_surjective N (x.val.toRingHom.toRatAlgHom)
  refine ⟨z, Subtype.ext ?_⟩
  change Sp.pt (char N z).toRingHom = _
  rw [hz]
  exact Sp.pt_toRingHom _

lemma hol_u (z : ℍ) : HolAt (u N) z :=
  regAt_subtype.mpr <| Sp.regAt_pt_iff.mpr <| regAt_pi'.mpr <| .of_forall fun w f =>
    regAt_upper_domain.mpr <| holAt_iff.mpr (char_analytic f w)

lemma u_conj (z : ℍ) :
    (u N z).val.map (conj : ℂ →+* ℂ) = (u N (J • z)).val := by
  change (Sp.pt _).map _ = Sp.pt _
  rw [Sp.pt_map]
  exact congrArg _ (RingHom.ext fun f => (char_conj f z).symm)

lemma y_diamond (γ : Gamma0 N) :
    ∃ F : Y N ⟶ Y N, ∀ z, F.pt (u N z) = u N (γ.val • z) := by
  obtain ⟨f, hf⟩ := diamond γ.property
  refine ⟨SFT.affMap f, fun z => Subtype.ext ?_⟩
  change (Sp.map _).pt (Sp.pt _) = Sp.pt _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  exact congrArg _ (RingHom.ext (hf z))

section
variable [Fact (5 ≤ N)]

lemma fibers_u : Fibers (Gamma1 N) (u N) := by
  intro z w
  rw [← char_fiber, Subtype.ext_iff]
  exact Sp.ptEquiv.symm.injective.eq_iff.trans
    ⟨fun e => AlgHom.ext (fun _ => DFunLike.congr_fun e _), congrArg _⟩

lemma chart_u (z : ℍ) : ChartAt (u N) z :=
  (fibers_u N).chart (.gamma1 Fact.out le_rfl) z (hol_u N z)
    (by rw [← dimY N (u N z).val.support]; exact (Y N).π.hasDim_an (u N z))

end

/-! ## Compactification -/

variable {N} (M : Resolution.Model (Y N).π)

lemma dimX (x) : M.π.rdim x = 1 := by
  refine congrFun (M.dense.equalizer M.π.isLocallyConstant_rdim.continuous
    (continuous_const (y := 1)) ?_) x
  funext y
  have h := M.j.rdim_comp M.π y
  rw [M.over, dimY, M.j.rdim_of_etale, zero_add] at h
  exact h.symm

variable [IsProjective M.π]

local instance proper : IsProper M.π := IsProjective.isProper _

abbrev X : SchFT ℚ where
  X := M.Y
  π := M.π
  sft := ⟨⟩

abbrev inc : Y N ⟶ X M := ⟨M.j, M.over⟩

abbrev C := (X M).pt Qc

local instance : CompactSpace (C M) := M.π.compactSpace_an Qc

local instance : T2Space (C M) := inferInstanceAs (T2Space (M.π.An Qc))

lemma pure : PureDim (C M) 1 := fun x => dimX M _ ▸ M.π.hasDim_an x

abbrev interiorRange : Set (C M) := range (inc M).pt

omit [Weighted] in
private lemma coordinate_injective {ι : Type} [Finite ι] {n : ℕ} {w : (ι → ℂ) × Cn n}
    (hd : HasDim w 1) (i : ι) :
    Function.Injective (fun v : (ι → ℂ) × Cn n => v.1 i) := by
  let := Fintype.ofFinite ι
  let p : (ι → ℂ) × Cn n →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (LinearMap.fst _ _ _)
  change Function.Injective p
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact fun a => ⟨(fun _ => a, 0), rfl⟩
  · rw [Module.finrank_self]
    exact (pureDim_model _ w).unique hd

lemma punctured (x : C M) : interiorRange M ∈ 𝓝[≠] x := by
  obtain ⟨n,e,hx,he⟩ := (M.snc.sncAt _).exists_anChart (x := x)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hx),
    self_mem_nhdsWithin] with y hy ne
  apply ((inc M).mem_range_analytic_pt _).mpr
  refine (M.range _).mpr ?_
  intro i hi
  obtain ⟨h,ey⟩ := (he _ hy i).mp hi
  obtain ⟨_,ex⟩ := (he _ hx i).mp h
  exact ne (e.injOn hy hx (coordinate_injective
    ((e.hasDim_iff hx).mpr (pure M x)) ⟨i,h⟩ (ey.trans ex.symm)))

lemma finite : (interiorRange M)ᶜ.Finite := by
  by_contra! h
  obtain ⟨x,-,ha⟩ := h.exists_accPt_of_subset_isCompact isCompact_univ (subset_univ _)
  unfold AccPt at ha
  exact ha.ne (inf_principal_eq_bot.mpr (by simpa using punctured M x))

lemma dense : Dense (interiorRange M) := by
  intro x
  refine mem_closure_iff_nhds.mpr fun s hs => ?_
  obtain ⟨e, hx⟩ := chart_to_complex (pure M x)
  have he : e '' (s ∩ insert x (interiorRange M)) ∈ 𝓝 (e x) := by
    rw [← e.map_nhds_eq hx]
    exact image_mem_map (inter_mem hs (insert_mem_nhds_iff.mpr (punctured M x)))
  obtain ⟨z,ne,y,⟨hy,h⟩,rfl⟩ := Filter.nonempty_of_mem
    (inter_mem (@self_mem_nhdsWithin _ _ (e x) ({e x}ᶜ)) (mem_nhdsWithin_of_mem_nhds he))
  exact ⟨y,hy,h.resolve_left (fun e => ne (congrArg _ e))⟩

def v : ℍ → C M := (inc M).pt ∘ u N

lemma range_v : range (v M) = interiorRange M := by
  rw [v, range_comp, (u_surjective N).range_eq, image_univ]

lemma dense_v : DenseRange (v M) := by
  rw [DenseRange, range_v]
  exact dense M

lemma openEmb : IsOpenEmbedding ((inc M).pt (s := Qc)) :=
  (inc M).isOpenEmbedding_pt _

lemma v_eq (z w : ℍ) : v M z = v M w ↔ u N z = u N w :=
  (openEmb M).injective.eq_iff

variable [Fact (5 ≤ N)]

lemma hv : Uniform (Gamma1 N) (v M) where
  small := .gamma1 Fact.out le_rfl
  dim := pure M
  chart z := ChartAt.comp (M.j.holIsoAt_an M.over (u N z)).exists_chart (chart_u N z)
  fibers z w := (v_eq M z w).trans (fibers_u N z w)
  finite := by
    rw [range_v]
    exact (finite M).subset fun _ h => h.2

lemma cusps :
    (interiorRange M)ᶜ = range (fun γ => (hv M).disk γ 0) := by
  rw [←range_v]
  exact (hv M).cusps' (dense_v M)

lemma diamond_pair [ExtendContinuous] (γ : Gamma0 N) :
    ∃ (G : X M ⟶ X M) (F : Y N ⟶ Y N),
      F ≫ inc M = inc M ≫ G ∧ ∀ z, F.pt (u N z) = u N (γ.val • z) := by
  obtain ⟨F,hF⟩ := y_diamond N γ
  have compat (z w : ℍ) : v M z = v M w → v M (γ.val • z) = v M (γ.val • w) := by
    rw [v_eq,v_eq,← hF, ← hF]
    exact congrArg _
  obtain ⟨g,cg,eg⟩ := (hv M).extend (dense_v M) γ.val compat
  have square (x : (Y N).pt Qc) :
      (F ≫ inc M).pt x = g ((inc M).pt x) := by
    obtain ⟨z,rfl⟩ := u_surjective N x
    rw [SFT.pt_comp,hF]
    exact (eg z).symm
  obtain ⟨G,hG,-,comm⟩ := ExtendContinuous.exists_morphism (algebraMap ℚ ℂ)
    (π := M.π) (ρ := M.π) g cg M.j M.dense (F ≫ inc M).hom
    ((F ≫ inc M).over.trans M.over.symm)
    (fun x => square ⟨x.val, by rw (occs := .pos [1]) [← M.over]; exact x.property⟩)
  exact ⟨⟨G,hG⟩, F, SFT.Hom.ext comm.symm, hF⟩

/-! ## Rationality of Taylor expansions at infinity -/

omit [Fact (5 ≤ N)] in section

lemma eval_u (z : ℍ) (r : Aff N) : (u N z).val.eval (Sp.raw r) = char N z r := by
  change (Sp.pt _).eval _ = _
  rw [Sp.eval_raw, Sp.toRingHom_pt]
  rfl

omit [Weighted] in
lemma expansion_ne {r : Aff N} (h : r ≠ 0) : expansion N r.val ≠ 0 :=
  (map_ne_zero_iff _ (affSeries_injective N)).mpr h

lemma tendsto_support (x : Sp (Aff N)) :
    Tendsto (fun z => (u N z).val.support) atImInfty (𝓝 x) := by
  intro s hs
  obtain ⟨_, ⟨r,rfl⟩,hx,hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hs
  have ne : r ≠ 0 := fun e => hx (e.symm ▸ x.asIdeal.zero_mem)
  rw [mem_map]
  filter_upwards [(char_expansion r).eventually_ne (expansion_ne ne)] with z hz
  apply hsub
  exact (Sp.complex_support_mem _ r).mpr (by rwa [← Sp.eval_raw,eval_u])

omit [Weighted] in
private lemma fraction {R : Type} [CommRing R] (x : Sp R) (a : (Sp R).Os x) :
    ∃ r s : R, s ≠ 0 ∧ a * Sp.raw s x = Sp.raw r x := by
  -- as in Geo.An.Eval
  let p : PrimeSpectrum R := x
  let B := (Spec.structureSheaf R).presheaf.stalk p
  have h (r) : Sp.raw r x = algebraMap R B r := Sp.raw_eq_germ r x
  obtain ⟨⟨r,s⟩,e⟩ := IsLocalization.surj p.asIdeal.primeCompl (show B from a)
  refine ⟨r,s, ?_, ?_⟩
  · exact fun e => s.property (e.symm ▸ p.asIdeal.zero_mem)
  · rw [h,h]
    exact e

lemma eventual_fraction {x : M.Y} {r : M.Y.Raw} (hr : M.Y.RegAt x r) :
    ∃ a b : Aff N, b ≠ 0 ∧ ∀ᶠ z in atImInfty,
      (v M z).val.eval r * char N z b = char N z a := by
  obtain ⟨_,hy,y,rfl⟩ := mem_closure_iff_nhds.mp (M.dense x) _ hr.eventually
  obtain ⟨a,b,ne,e⟩ := fraction y (M.j.rawMap r y)
  have he := ((hy.map M.j y).mul (Sp.regAt_raw b _)).eventuallyEq (Sp.regAt_raw a _) e
  refine ⟨a,b,ne,?_⟩
  filter_upwards [(tendsto_support y).eventually he] with z hz
  rw [←eval_u, ←eval_u]
  change (M.j.pt _).eval _ * _ = _
  rw [Scheme.pt.eval_pt, ←map_mul]
  exact Scheme.pt.eval_congr _ hz

end

lemma disk_one (z : ℍ) : (hv M).disk 1 (q 1 z) = v M z := by
  simpa only [width_one,one_smul] using (hv M).disk_q 1 z

lemma rat {r : M.Y.Raw}
    (hr : M.Y.RegAt ((hv M).disk 1 0).val.support r) (n : ℕ) :
    ∃ a : ℚ, (a : ℂ) =
      iteratedDeriv n (fun t => ((hv M).disk 1 t).val.eval r) 0 := by
  let f := fun t => ((hv M).disk 1 t).val.eval r
  have hf : AnalyticAt ℂ f 0 := holAt_iff.mp
    ((hr.holAt_eval.comp regAt_subtype_val).comp ((hv M).chart_disk 1).regAt)
  obtain ⟨a,b,ne,e⟩ := eventual_fraction M hr
  have eq : (HahnSeries.ofPowerSeries ℤ ℂ) (taylorSeries 0 f) =
      expansion N a.val / expansion N b.val := by
    rw [eq_div_iff (expansion_ne ne)]
    refine HasExpansion.unique ?_ (char_expansion a)
    apply ((HasExpansion.ofDisk_taylor hf).mul (char_expansion b)).congr
    filter_upwards [e] with z hz
    simpa only [Pi.mul_apply,Function.comp_apply,f,disk_one] using hz
  have h := over_coe.mp (eq.symm ▸ (rational a).rat.div (rational b).rat) n
  rw [coeff_taylorSeries] at h
  apply mem_rats.mp
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simpa only [div_mul_cancel₀ _ hne]
    using rats.mul_mem h (natCast_mem rats n.factorial)

/-! ## Package -/

variable [ExtendContinuous]

abbrev curve : CurveModel N where
  hM := Fact.out
  X := X M
  Y := Y N
  inc := inc M
  dim_X := dimX M
  u := u N
  chart_u z := (chart_u N _).comp (chart_ofComplex z.im_pos)
  surj_u := u_surjective N
  u_eq_iff := fibers_u N _ _
  u_conj := u_conj N
  disk := (hv M).disk
  width := width (Gamma1 N)
  width_one := width_one N
  width_pos := width_pos _
  width_dvd := width_dvd N (Modular.gamma_le_gamma1 N)
  width_mem := width_mem _
  disk_q := (hv M).disk_q
  chart_disk := (hv M).chart_disk
  cusps := cusps M
  finite_cusps := cusps M ▸ finite M
  rational := rat M
  diamondX γ := (diamond_pair M γ).choose
  diamondY γ := (diamond_pair M γ).choose_spec.choose
  diamond_inc γ := (diamond_pair M γ).choose_spec.choose_spec.1
  diamond_u γ := (diamond_pair M γ).choose_spec.choose_spec.2

omit [Fact (5 ≤ N)] [ExtendContinuous] in
lemma reg (r : Aff N) : (Y N).X.RegOn univ (Sp.raw r) :=
  fun _ _ => Sp.regAt_raw _ _

def base : KSBase N where
  toCurveModel := curve M
  p := Sp.raw (pAff N)
  q := Sp.raw (qAff N)
  reg_p := reg _
  reg_q := reg _
  disc w := by
    have h := (unit_discr N).map ((Y N).X.ptOs w).toRingHom
    rw [discrAff,map_sub,map_pow,map_mul,map_ofNat,map_pow] at h
    exact h
  s := frame N ∘ times N
  ne_s _ := frame_ne _
  analytic_s := analytic_times_comp rational_frame.weak.holo
  cusp k f hf := by
    obtain ⟨h, hd⟩ := pulled_cusp f hf
    refine ⟨Sp.raw (normalized k h), reg _, fun z => ?_, ?_⟩
    · refine (eval_u _ _).trans ?_
      rw [char, ev_normalized, Function.comp_apply, divideBy_times]
      rfl
    · intro K Γ _ _ _ v hv w
      rw [Sp.eval_raw,Sp.eval_raw,Sp.eval_raw]
      exact cusp_alternatives h hd v w.toRingHom.toRatAlgHom
  qexp r hr := by
    obtain ⟨a,rfl⟩ := Sp.exists_raw r hr
    obtain ⟨d,f,hf,he⟩ := char_tame a
    refine ⟨d,f,hf,?_⟩
    filter_upwards [he] with z hz
    rw [eval_u]
    simpa [q] using hz
  qexp_s := by
    obtain ⟨p,hp,e,h⟩ := frame_tame (N := N)
    exact ⟨p,hp,e,by simpa [q] using h⟩

def package : CurvePackage N where
  toKSBase := base M
  eval_p z := (eval_u z (pAff N)).trans (ev_p N _)
  eval_q z := (eval_u z (qAff N)).trans (ev_q N _)
  smul_s γ := frame_smul γ.property
  diamond_s γ := by
    obtain ⟨r,h⟩ := diamond_frame γ.property
    exact ⟨Sp.raw r, reg r, fun z => (eval_u z r).trans (h z)⟩
  torsion := ⟨Sp.raw (xAff N), Sp.raw (yAff N), reg _, reg _, fun z =>
    ⟨(eval_u z _).trans (char_x z), (eval_u z _).trans (char_y z)⟩⟩

end Package

/-- Rational modular curves with the arithmetic and analytic data. -/
public theorem assemblyStepCurvePackages [Weighted] [Resolution] [ExtendContinuous] :
    CurvePackages where
  exists_package N hN := by
    have : NeZero N := ⟨by omega⟩
    have : Fact (5 ≤ N) := ⟨hN⟩
    obtain ⟨M, proj, -⟩ := Resolution.compactifyAffine (Package.Y N).π (Package.smoothY N)
    exact ⟨Package.package M⟩

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
