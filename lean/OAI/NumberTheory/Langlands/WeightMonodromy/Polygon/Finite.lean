module

public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.InertiaAPI
public import OAI.NumberTheory.Langlands.PolygonMore
public import OAI.ArithmeticGeometry.Langlands.UnramifiedComparison.Unramified
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeConsequences
public import OAI.NumberTheory.Langlands.PNT.PNTDensity

import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import Mathlib.RepresentationTheory.Invariants
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.Baire
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.GeomRes
import OAI.ArithmeticGeometry.Langlands.ExpEstimates
import OAI.NumberTheory.Langlands.RootBound
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# Finite image

Zero HT gives bounded integral traces at good places in a fixed number
field, hence the trace is constant on an open subgroup. On restriction the
action is thus unipotent. To prove it's already trivial, we also apply the
first step to auxiliary characters: a nonzero additive matrix entry would
exponentiate (after scaling) to a geometric line of zero HT with infinite
image.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Polygon

open ArithmeticGeometry.Langlands Langlands
open _root_.Filter Topology

variable [PeriodRings] [GeoAPI]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}
local notation "k" => QpBar p

section
variable [GoodPrimeConsequences] [PNT.FrobeniusDensity]

private lemma finite_trace (hx : X.Geometric) (hr : X.HTRange 0 0) :
    (Set.range X.char).Finite := by
  have he : X.Effective := fun τ i h => (hr τ i h).1
  have hw : X.GoodWeight 0 := by
    refine (GoodPrimeConsequences.goodWeight_iff hx).mpr fun Y hs h => ?_
    simpa using (hr.of_subquotient hx h).arithWeight_mem (hx.of_subquotient h) hs.dim_pos.ne'
  let i := (IsAlgClosed.lift (R := ℚ) (S := AlgClosure ℚ) (M := k)).toRingHom
  obtain ⟨E, hE, hf⟩ := GoodPrimeConsequences.traceField hx i
  let j := i.comp E.val.toRingHom
  have : NumberField E := ⟨⟩
  have hb := (NumberField.Embeddings.finite_of_norm_le E ℂ X.dim).image j
  refine hb.subset ?_
  generalize hs : j '' _ = s at hb ⊢
  have ht : {v | X.aFrobTrace v ∈ s} ∈ degreeOne F := by
    unfold FRep.GoodWeight at hw
    unfold FRep.TraceField at hf
    filter_upwards [hf, hw.degreeOne, (GoodPrimeConsequences.integral hx he).degreeOne]
      with v ht hb' hi
    obtain ⟨x, hx', hx''⟩ := ht
    let y : E := ⟨x, hx'⟩
    have hy : j y = X.aFrobTrace v := hx''.symm
    have hiy : IsIntegral ℤ (j y) := hy.symm ▸ FRep.integral_aFrobTrace_of_roots hi
    have hby : AllNormLe y X.dim := by
      apply (allNormLe_map_iff j).mp
      simpa [hy] using FRep.bound_aFrobTrace_of_roots (fun x h => (hb' x h).le)

    rw [← hs]
    refine ⟨y, ⟨?_, fun φ => (hby.map φ).norm_le⟩, hy⟩
    exact (isIntegral_algHom_iff (RingHom.toIntAlgHom j) j.injective).mp hiy
  rintro _ ⟨g, rfl⟩
  have hd := PNT.FrobeniusDensity.dense_arithmetic ht
  refine (hb.isClosed.preimage hx.isContinuous.continuous_char).closure_subset
    (closure_mono ?_ (hd g))
  rintro _ ⟨v, hv, σ, rfl⟩
  rw [Set.mem_preimage, X.char_conj]
  exact hv

end

open Langlands.FRep

omit [PeriodRings] [GeoAPI] in
private lemma nil_trivial {K G : Type} [Field K] [CharZero K] [Group G]
    (Y : FRep K G) (hc : ∀ g, Y.char g = Y.dim)
    (h : ∀ v : Y, (∀ g g', Y.ρ g (Y.ρ g' v - v) = Y.ρ g' v - v) →
      ∀ g, Y.ρ g v = v)
    (g : G) (v : Y) :
    Y.ρ g v = v := by
  let S : Y.Subrep := ⟨Representation.invariants Y.ρ, fun a x hx => by rwa [hx a]⟩
  by_contra ne
  have hv : Y.mkQ S v ≠ 0 := fun e => ne (((Y.mkQ_eq_zero S).mp e) g)
  have : Nontrivial (Y.quot S) := ⟨_,_,hv⟩
  obtain ⟨T, ht⟩ := (Y.quot S).exists_simple_sub Module.finrank_pos
  have sub := ((Y.quot S).ses_sub_quot T).isSubquotient_left.trans
      (Y.ses_sub_quot S).isSubquotient_right
  have hfac := ((irr_mem_factors _ ht).mpr sub)
  have eq : Y.factors = ((1 : FRep K G).copies Y.dim).factors := by
    rw [factors_eq_iff_char_eq]
    ext; simp [hc]
  rw [eq, factors_copies, factors_one, Multiset.mem_nsmul, Multiset.mem_singleton] at hfac
  obtain ⟨e⟩ : (1 : FRep K G).Iso ((Y.quot S).sub T) :=
    cl_eq_iff.mp (congrArg Subtype.val hfac.2.symm)
  obtain ⟨w, hw⟩ := Y.mkQ_surjective S (e (1 : K)).val
  have h0 : Y.mkQ S w = 0 := by
    rw [Y.mkQ_eq_zero]
    apply h w
    intro a b
    have : Y.ρ b w - w ∈ S := by
      rw [← Y.mkQ_eq_zero S, map_sub, sub_eq_zero, ← ρ_quot, hw]
      exact congrArg Subtype.val (e.isIntertwining _ _ b (1 : K)).symm
    exact this a
  exact (map_ne_zero_iff e e.injective).mpr (show (1 : K) ≠ 0 from one_ne_zero)
    (Subtype.ext (hw.symm.trans h0))

omit [PeriodRings] [GeoAPI] in
private lemma exponentiate
    {G E : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [NontriviallyNormedField E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsUltrametricDist E]
    (f : G → E) (hc : Continuous f) (ha : ∀ g h, f (g*h) = f g + f h) :
    ∃ χ : G →* E, Continuous χ ∧ ∀ g, χ g = 1 ↔ f g = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  have hB : 0 < C + 1 := by linarith [hC (Set.mem_range_self 1), norm_nonneg (f 1)]
  obtain ⟨t, ht, ht'⟩ :=
    NormedField.exists_norm_lt E (div_pos (pExpRadius_pos p) hB)
  have hb (g) : ‖t * f g‖ < pExpRadius p := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((hC (Set.mem_range_self g)).trans (by linarith)) ht.le) ((lt_div_iff₀ hB).mp ht')
  have ho : f 1 = 0 := by simpa using ha 1 1
  refine ⟨⟨⟨fun g => NormedSpace.exp (t * f g), by simp [ho]⟩, fun g h => ?_⟩, ?_, ?_⟩
  · simp only [ha, mul_add]
    exact NormedSpace.exp_add_of_mem_ball (mem_pExpRadius p (hb _)) (mem_pExpRadius p (hb _))
  · refine (NormedSpace.continuousOn_exp (𝕂 := ℚ_[p])).comp_continuous (continuous_const.mul hc)
      (fun g => mem_pExpRadius p (hb g))
  · intro g
    change NormedSpace.exp (t * f g) = 1 ↔ _
    rw [← sub_eq_zero, ← norm_eq_zero, norm_exp_sub_one p (hb g),
      norm_eq_zero, mul_eq_zero, or_iff_right (norm_pos_iff.mp ht)]

variable [LocalWDData] [UnramifiedComparison]

omit [GeoAPI] in
private lemma of_unram (hc : X.IsContinuous) (hf : X.FinitelyRamified)
    (hu : ∀ v : FinPlace F, v.p.val = p → X.UnramifiedAt v) :
    X.Geometric ∧ X.HTRange 0 0 := by
  have h (v : FinPlace F) (hp : (resChar v.Comp).val = p) :=
    UnramifiedComparison.compare hp (hc.loc v) (hu v (by rwa [v.resChar_comp] at hp))
  refine ⟨⟨hc,hf,fun v => ⟨hc.loc v, fun hp => (h v hp).1.dRAdmissible hp⟩⟩, fun τ => ?_⟩
  induction τ using pEmbedding_induction with
  | localize v τ =>
    rw [ht_local, (h v τ.resChar_eq).2.1]
    simp [Multiset.mem_replicate]

omit [PeriodRings] [GeoAPI] [LocalWDData] [UnramifiedComparison] in
private lemma finite_kills {G M K : Type} [Group G] [Monoid M] [Field K] [CharZero K]
    (φ : G →* M) (hf : (Set.range φ).Finite)
    (f : G → K) (ha : ∀ g h, f (g*h) = f g + f h)
    (h : ∀ g, φ g = 1 → f g = 0)
    (g : G) : f g = 0 := by
  have ho : f 1 = 0 := by simpa using ha 1 1
  have hp (n : ℕ) : f (g^n) = n * f g := by
    induction n with
    | zero => simp [ho]
    | succ n ih => rw [pow_succ, ha, ih, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨m, _, n, _, mn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun n : ℕ => φ (g^n)) (fun n _ => Set.mem_range_self _) hf
  have he := ha (g^m / g^n) (g^n)
  rw [div_mul_cancel, h (g^m / g^n) (by rw [div_eq_mul_inv, map_mul, e, ← map_mul, mul_inv_cancel,
    map_one]), hp, hp, zero_add] at he
  by_contra ne
  exact mn (Nat.cast_injective (mul_right_cancel₀ ne he))

variable [GoodPrimeConsequences] [PNT.FrobeniusDensity] [GeoInertiaAPI]

private lemma trivial (hx : X.Geometric) (hr : X.HTRange 0 0)
    (ht : ∀ g, X.char g = X.dim) (g) (v : X) :
    X.ρ g v = v := by
  refine nil_trivial X ht (fun w hw σ => (Module.Free.chooseBasis k X).ext_elem
    fun j => ?_) g v
  let l := (Module.Free.chooseBasis k X).coord j
  change l (X.ρ σ w) = l w
  obtain ⟨E, hE, hE'⟩ := hx.isContinuous.exists_finite_coeff ℚ_[p]
    (fun _ : Unit => w) (fun _ : Unit => l)
  let f (g : AbsGal F) : E := ⟨l (X.ρ g w - w), by
    rw [map_sub]; exact E.sub_mem (hE' g () ()) (by simpa using hE' 1 () ())⟩
  have fa (g h) : f (g*h) = f g + f h := by
    have e := hw g h
    rw [map_sub] at e
    apply Subtype.ext
    change l (X.ρ (g*h) w - w) = l _ + l _
    rw [← map_add, map_mul, Module.End.mul_apply, ← e]
    abel_nf
  have fc : Continuous f := continuous_induced_rng.mpr (by
    simpa only [Function.comp_def, f, map_sub] using!
      (hx.isContinuous w l).sub (continuous_const (y := l w)))
  have := FiniteDimensional.complete ℚ_[p] E
  obtain ⟨c, hc, hc'⟩ := exponentiate (p := p) f fc fa
  let χ := E.val.toMonoidHom.comp c
  let Y := FRep.line χ
  have hk (g) : χ g = 1 ↔ f g = 0 := by rw [← hc']; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have yc : Y.IsContinuous := (isContinuous_line_iff _).mpr hc.subtype_val
  have fk (g) (h : X.ρ g = 1) : f g = 0 := Subtype.ext (by simp [f,h])
  have yk (v : FinPlace F)
      (h : ∀ g ∈ AbsGal.inertia v.Comp, f (v.loc.galMap g) = 0) :
      Y.UnramifiedAt v := by
    intro g hg
    apply LinearMap.ext; intro x
    change χ (v.loc.galMap g) * x = x
    rw [(hk _).mpr (h g hg), one_mul]
  have yf : Y.FinitelyRamified :=
    hx.finitelyRamified.mono fun v hv => yk v fun g hg => fk _ (hv g hg)
  have yp (v : FinPlace F) (hp : v.p.val = p) : Y.UnramifiedAt v := by
    have hf := (hx.loc v).finite_inertia (by rwa [v.resChar_comp]) fun τ i hi => by
      rw [← X.ht_local] at hi
      exact Set.mem_singleton_iff.mp (by simpa using hr _ _ hi)
    apply yk
    let I := AbsGal.inertia v.Comp
    intro g hg
    exact finite_kills ((X.loc v).ρ.comp I.subtype)
      (hf.subset (by rintro _ ⟨a,rfl⟩; exact ⟨a.val,a.2,rfl⟩))
      (fun a : I => f (v.loc.galMap a)) (fun _ _ => by simp [fa])
      (fun _ => fk _) ⟨g,hg⟩
  obtain ⟨yg,yr⟩ := of_unram yc yf yp
  have hχ : (Set.range χ).Finite := by
    rw [show (χ : AbsGal F → k) = Y.char from funext fun a => (char_line χ a).symm]
    exact finite_trace yg yr
  have z := finite_kills χ hχ f fa (fun g => (hk g).mp) σ
  exact sub_eq_zero.mp (by simpa [f] using congrArg Subtype.val z)

public theorem ht_zero_iff_finite (hx : X.Geometric) :
    X.HTRange 0 0 ↔ (Set.range X.ρ).Finite := by
  refine ⟨fun hr => ?_, fun hf τ => ?_⟩
  · have hn : {g | X.char g = X.dim} ∈ 𝓝 (1 : AbsGal F) := by
      have := (finite_trace hx hr).fintype
      filter_upwards [hx.isContinuous.continuous_char.rangeFactorization.continuousAt
        ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))] with g hg
      simpa using congrArg Subtype.val (Set.mem_singleton_iff.mp hg)
    obtain ⟨K, hK, hu⟩ := (krullTopology_mem_nhds_one_iff F (AlgClosure F) _).mp hn
    let U : OpenSubgroup (AbsGal F) :=
      ⟨K.fixingSubgroup, K.fixingSubgroup.isOpen_of_mem_nhds
        ((krullTopology_mem_nhds_one_iff ..).mpr ⟨K,hK,le_rfl⟩)⟩
    obtain ⟨L, _, f, hf, e⟩ := ClosureHom.exists_range U
    let := f.base.toAlgebra
    have : FiniteDimensional F L := hf
    have : NumberField L := NumberField.of_module_finite F L
    have htr := trivial (hx.galRes f) (fun τ => by rw [hx.ht_galRes]; exact hr _)
      (fun g => hu (show f.galMap g ∈ U.toSubgroup by rw [← e]; exact ⟨g,rfl⟩))
    have hop : X.OpenKer := by
      rw [openKer_iff_eventually]
      filter_upwards [U.isOpen.mem_nhds U.one_mem] with g hg
      change g ∈ U.toSubgroup at hg
      rw [← e] at hg
      obtain ⟨g,rfl⟩ := hg
      exact LinearMap.ext (htr g)
    simpa using hop.finite_image isCompact_univ
  · rw [(hx.isContinuous.openKer_of_finite hf).ht_eq]
    simp [Multiset.mem_replicate]

public theorem ht_constant_iff_finite (hx : X.Geometric) (t : ℤ) :
    X.HTRange t t ↔ (Set.range (X.tate (-t)).ρ).Finite := by
  rw [← ht_zero_iff_finite (hx.tate _)]
  unfold FRep.HTRange
  simp [hx.ht_tate, ← sub_eq_add_neg, sub_eq_zero]

public theorem ufm : UnramifiedFontaineMazur := by
  intro _ _ _ _ _ Y hc hf hu
  obtain ⟨g,h⟩ := of_unram hc hf hu
  exact (ht_zero_iff_finite g).mp h

end OAI.NumberTheory.Langlands.WeightMonodromy.Polygon
