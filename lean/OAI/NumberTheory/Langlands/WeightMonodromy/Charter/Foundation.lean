module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.World.Purity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Backdrop
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.GeoFrobenius
import OAI.ArithmeticGeometry.Langlands.Geo.Verify.Degree
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.WD.Grade
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.RootsBase

/-! # Instantiate global theory data and A -/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

open ArithmeticGeometry.Langlands

open Function Filter Topology WeilDegree

public theorem background : Background where
  residue v := ⟨rfl, v.one_lt_q, rfl⟩
  alg _ := inferInstance
  norm _ _ _ _ _ := norm_algebraMap'' ..

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem covers (g : AbsGal K) :
    (∃ x : LocalWeil K, deg x = 0 ∧ LocalWeil.toGalois K x = g) ↔
    g ∈ AbsGal.inertia K := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact (LocalWeil.mem_inertia x).mp h
  · intro h
    obtain ⟨x,e,t⟩ := LocalWeil.exists_lift_na g 0 (by rw [show AbsGal.degree K g = 1 from h]; simp)
    exact ⟨x,t,e⟩

private theorem degree_one (x : LocalWeil K) (h : deg x = 1) :
    ∀ a, ‖a‖ ≤ 1 → ‖LocalWeil.toGalois K x a - a ^ resCard K‖ < 1 := by
  have e := LocalWeil.degree_toGalois x
  rw [← LocalWeil.deg_eq,h] at e
  simpa only [pow_one] using (Geo.Verify.degree K _ 1).mp
    (show AbsGal.degree K (LocalWeil.toGalois K x) = _
      from Multiplicative.toAdd.injective (by simpa using e))

private theorem smooth {k : Type} [Field k] [CharZero k] (d : WD k (LocalWeil K)) :
    ∃ U ∈ 𝓝 (1 : AbsGal K), ∀ g, deg g = 0 → LocalWeil.toGalois K g ∈ U → d.r.ρ g = 1 := by
  obtain ⟨s,hs,e⟩ :=
    (LocalWeil.isClosedEmbedding_toGalois_degree K).isInducing.isOpen_iff.mp d.openKer
  let c := fun g : AbsGal K => (g, (1 : Multiplicative ℤ))
  refine ⟨c ⁻¹' s, (hs.preimage (continuous_id.prodMk continuous_const)).mem_nhds ?_, ?_⟩
  · have h : (1 : LocalWeil K) ∈ (d.r.ρ.ker : Set _) := d.r.ρ.ker.one_mem
    rw [← e] at h
    simpa using h
  intro g hg l
  change g ∈ (d.r.ρ.ker : Set _)
  rw [← e, Set.mem_preimage]
  rw [show LocalWeil.degree K g = 1 from hg]
  exact l

end

variable {F : Type} [Field F] [NumberField F]

private theorem site_spec (v : FinPlace F) : (camp v).Spec where
  dense := v.toPlace.denseRange
  norm_p := v.norm_p
  center x := by
    change ‖algebraMap F v.Comp _‖ < 1 ↔ _
    rw [Place.norm_algebraMap]
    exact v.abv_int_lt_one_iff x
  over := v.loc.commutes
  equivariant := v.loc.bar_galMap
  continuous := v.loc.galMap.continuous
  injective := LocalWeil.injective_toGalois v.Comp
  degree := WeilDegree.deg_mul
  inertia g := (covers (K := v.Comp) g).trans (by simpa [AbsGal.mem_inertia] using Geo.Verify.degree v.Comp g 0)
  one := deg_frob (LocalWeil v.Comp)
  lift := by
    have h := degree_one _ (deg_frob (LocalWeil v.Comp))
    rw [v.resCard_comp] at h
    exact h

public theorem valid (v : FinPlace F) {k : Type} [Field k] [CharZero k]
    (d : WD k (LocalWeil v.Comp)) :
    (forget d).Valid (camp v) where
  nil := d.nilpotent
  relation g := LinearMap.ext fun x => by
    have h := d.relation g x
    rw [LocalWeil.q_eq, v.resCard_comp] at h
    exact h
  smooth := smooth d

public theorem monodromy {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W]
    [WeilDegree W] (d : WD k W) :
    Monodromy (forget d) d.fil :=
  let h := d.fil_isMonodromyFiltration
  ⟨h.mono, h.low, h.high, fun g _ _ => d.act_mem_fil g, fun _ _ => h.step,
    fun j _ => h.inj j, fun j _ => h.surj j⟩

private theorem cyclotomic (p : ℕ) [Fact p.Prime] (g : AbsGal F) (n : ℕ) :
    ∃ a : ℕ, ‖cycloPow F p 1 g - a‖ ≤ (p : ℝ)⁻¹ ^ n ∧
      ∀ z, z ^ p ^ n = 1 → g z = z ^ a := by
  refine ⟨_, ?_, fun z => cyclo_spec p g z⟩
  rw [cycloPowOver_apply, zpow_one, ← map_natCast (algebraMap ℚ_[p] (QpBar p)),
    ← map_sub, norm_algebraMap'', ← PadicInt.coe_natCast, ← PadicInt.coe_sub]
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  apply (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    ZMod.natCast_zmod_val, sub_self]

/-- Side comparisons: Frobenius elements and residue parameters, Weil topology. -/
public theorem places (v : FinPlace F) :
    resChar v.Comp = v.p ∧ resCard v.Comp = v.q ∧ WeilDegree.q (LocalWeil v.Comp) = v.q ∧
    IsClosedEmbedding (fun w : LocalWeil v.Comp => ((camp v).send w, (camp v).deg w)) ∧
    (∃ x, (camp v).deg x = 1 ∧
      (camp v).send x = AbsGal.aFrob v.Comp ∧
      (camp v).gal ((camp v).send x) = v.aFrob) ∧ v.gFrob = v.aFrob⁻¹ := by
  refine ⟨v.resChar_comp, v.resCard_comp, v.resCard_comp,
    LocalWeil.isClosedEmbedding_toGalois_degree _, ?_, v.gFrob_eq⟩
  obtain ⟨x,hx,h⟩ := LocalWeil.exists_lift_na (AbsGal.aFrob v.Comp) 1 (by simp)
  exact ⟨x, h, hx, congrArg _ hx⟩

variable [PeriodRings] [LocalWDData]

public abbrev library (p : ℕ) [Fact p.Prime] : Library p :=
  fun F _ _ => {
    s := camp
    view := vista p
    ht := FRep.ht
    M := fun X v => (X.wd v).fil
    χ := cycloPow F p 1
  }

variable {p : ℕ} [Fact p.Prime]

private theorem properties [GeoAPI] [LocalWDTheory] (v : FinPlace F) :
    (vista p v).Properties where
  valid _ := valid _ _
  dim h := FRep.LocalGeometric.localWD_dim h
  ht h _ := FRep.LocalGeometric.localHT_card h
  embeds h h' f := (FRep.LocalGeometric.localWDMap_injective h h' f).mpr
  maps {X _} _ _ f x :=
    ⟨fun g => (FRep.localWDMap (K := v.Comp) X f).intertwine g x,
      (FRep.localWDMap (K := v.Comp) X f).map_N x⟩
  sub h := FRep.LocalGeometric.sub h

public theorem unramified (X : GaloisRep p F) (v : FinPlace F) :
    (library p F).Unramified X v ↔ X.UnramifiedAt v := by
  constructor
  · intro h g hg
    obtain ⟨x,e,rfl⟩ := (covers g).mpr hg
    exact h x e
  · intro h x hx
    exact h _ ((covers _).mp ⟨x,hx,rfl⟩)

public theorem finitelyRamified (X : GaloisRep p F) :
    (library p F).FinitelyRamified X ↔ X.FinitelyRamified := by
  simp only [World.FinitelyRamified, unramified]
  rfl

public theorem geometric (X : GaloisRep p F) :
    (library p F).Geometric X ↔ X.Geometric := by
  rw [World.Geometric, finitelyRamified]
  constructor
  · rintro ⟨c,f,h⟩
    exact ⟨c,f, fun v =>
      ⟨c.loc v, fun e => FRep.LocalGeometric.dRAdmissible
        (h v (by rwa [v.resChar_comp] at e)) e⟩⟩
  · exact fun h => ⟨h.isContinuous, h.finitelyRamified, fun v _ => h.loc v⟩

public theorem weight (X : GaloisRep p F) :
    (library p F).weight X = X.arithWeight := by
  rw [World.weight, finsum_eq_sum_of_fintype]
  rfl

public theorem oneWeight (X : GaloisRep p F) (a : ℚ) (h : (library p F).OneWeight X a) :
    ∀ Y, FRep.Simple Y → Y.IsSubquotient X → (Y.arithWeight : ℝ) = a :=
  fun Y hs hy => by rw [← weight, h Y hs hy]

public theorem basics [GeoAPI] [LocalWDTheory] : (library p F).Basics where
  sites := site_spec
  views := properties
  local_good h := ((geometric _).mp h).loc
  extend τ := by
    induction τ using pEmbedding_induction with
    | localize v τ =>
      exact ⟨v, by rw [← v.resChar_comp]; exact PEmbedding.nonempty_iff.mp ⟨τ⟩, τ,rfl⟩
  labels {X} _ v _ := X.ht_local v
  length h := ((geometric _).mp h).ht_card
  embeddings := by rw [Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  degree := Module.finrank_pos
  sockets v := PEmbedding.nonempty_iff.trans (by rw [v.resChar_comp])
  simple := FRep.Simple.dim_pos
  subquotient h e := (geometric _).mpr (((geometric _).mp h).of_subquotient e)
  iso _ e := ⟨e.ht, by rw [weight, weight, FRep.arithWeight, FRep.arithWeight, e.ht, e.dim]⟩
  filtration _ _ := monodromy _
  cyclotomic := cyclotomic p
  orientation := ⟨(geometric _).mpr (FRep.geometric_tateLine 1), FRep.ht_tateLine 1⟩

open IntermediateField Module Module.End

variable {X : GaloisRep p F}

private theorem grade {v : FinPlace F} {g : LocalWeil v.Comp} {j α}
    (h : (library p F).GradeRoot X v g j α) :
    α ∈ ((X.wd v).gr j).roots g := by
  obtain ⟨x,u,b,c⟩ := h
  let d := X.wd v
  let y : d.filRep j := ⟨x,u⟩
  rw [FRep.roots, FRep.charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    ← hasEigenvalue_iff_isRoot_charpoly]
  refine hasEigenvalue_of_hasEigenvector (x := d.mkGr j y) ?_
  rw [hasEigenvector_iff, mem_eigenspace_iff, Ne, WD.mkGr_eq_zero]
  refine ⟨?_, b⟩
  exact ((d.mkGr j).isIntertwining _ _ _ _).symm.trans
    (((d.mkGr_eq _ _).mpr c).trans (map_smul _ α y))

private theorem pure
    (i : ∃ z : ℤ, X.arithWeight = z)
    (h : ∀ v, PureAt X v X.arithWeight) :
    (library p F).Pure X := by
  simp only [World.Pure, weight]
  refine ⟨i, fun v g _ j α e => ?_⟩
  have n := (h v).graded g j α (grade e)
  exact ⟨n.1, fun γ => (((hasAllNorm_map_iff (ℚ⟮α⟯).val
    (x := AdjoinSimple.gen ℚ α)).mp n).map γ).norm⟩

public theorem purity [GlobalWeightMonodromy] [LocalWDTheory] :
    (library p F).WeightMonodromyAndIntegrality where
  simple h s :=
    have g := (geometric _).mp h
    pure ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.weight g).weight_int s) (fun v => (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace g v).pure s)
  factors {X a} h s := by
    have g := (geometric _).mp h
    by_cases d : X.dim = 0
    · refine ⟨⟨⟨0, by simp [weight, FRep.arithWeight, d]⟩, ?_⟩, by simp [d]⟩
      rintro v _ _ _ _ ⟨x,_,e,_⟩
      have v0 : (X.wd v).r.dim = 0 := (g.loc v).localWD_dim.trans d
      have : Subsingleton (X.wd v) := finrank_zero_iff.mp v0
      exact (e (by rw [show x = 0 from Subsingleton.elim (α := X.wd v) x 0]; exact Submodule.zero_mem _)).elim
    obtain ⟨w,i,m⟩ := (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.weight g).common d (oneWeight X a s)
    rw [weight]
    refine ⟨pure ⟨i, by exact_mod_cast w.trans m⟩ ?_, fun _ => by exact_mod_cast w⟩
    rw [w]
    exact fun v => (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace g v).common (oneWeight X a s)
  integrality h a b k v _ l _ _ e :=
    ⟨by rintro rfl; exact FRep.zero_notMem_roots _ _ (grade e),
     (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace ((geometric _).mp h) v).integral_graded
      (a := a) (b := b) k _ l _ _ (grade e)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
