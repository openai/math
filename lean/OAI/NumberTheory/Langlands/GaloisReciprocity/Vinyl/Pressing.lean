module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Display
public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ThresholdProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Track
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.RootsBasic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Bridge
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.WD.WDFactorsMap
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Pressing discs from a rendering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open _root_.Filter Function Set

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {L : Type} [NontriviallyNormedField L]

/-- Weak form of reciprocal image needed here. -/
structure Rendering (p : Nat.Primes) (ι : L ≃+* ℂ) (X : URep (ZF K (.id ℚ)))
    (Y : FRep L (AbsGal ℚ)) : Prop where
  cont : Y.IsContinuous
  dim : Y.dim = X.dim
  unram (w : FinPlace ℚ) : Good X w → w.p ≠ p →
    ∀ x ∈ AbsGal.inertia w.Comp, Y.ρ (w.loc.galMap x) = 1
  match_trace (w : FinPlace ℚ) : Good X w → w.p ≠ p →
    ∀ z ∈ frobs K (.id ℚ) w, ∀ j : ℤ, ι (Y.char (w.aFrob ^ j)) = X.char (z ^ j)

variable [IsUltrametricDist L] [IsAlgClosed L]

private theorem norm_char (Y : FRep L (AbsGal ℚ)) (hc : Y.IsContinuous) (g : AbsGal ℚ) :
    ‖Y.char g‖ ≤ 1 := by
  have root : ∀ a ∈ Y.roots g, ‖a‖ ≤ 1 := by
    intro a ha
    have ev : Module.End.HasEigenvalue (Y.ρ g) a := (Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mpr
      (Polynomial.isRoot_of_mem_roots ha)
    obtain ⟨v,hv⟩ := ev.exists_hasEigenvector
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one L hv.2
    obtain ⟨r,hr⟩ := (isCompact_range (hc v f).norm).bddAbove
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r h
    refine hn.not_ge (hr ⟨g ^ n, ?_⟩)
    change ‖f (Y.ρ (g ^ n) v)‖ = ‖a‖ ^ n
    rw [map_pow, hv.pow_apply, map_smul, hf, smul_eq_mul, mul_one, norm_pow]
  rw [← FRep.sum_roots]
  generalize Y.roots g = s at *
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.sum_cons]
    simp only [Multiset.mem_cons, forall_eq_or_imp] at root
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le root.1 (ih root.2))

open integers

theorem render [PNT.FrobeniusDensity]
    (X : URep (ZF K (.id ℚ)))
    (nonempty : ∀ w, (frobs K (.id ℚ) w).Nonempty)
    (cof : ∀ᶠ w in cofinite, Good X w)
    {E : Type} [Field E] [NumberField E] (v : FinPlace E)
    (i : v.Comp →+* L) (iso : Isometry i) (ι : L ≃+* ℂ)
    (field : ∀ᶠ w in cofinite, ∀ z ∈ frobs K (.id ℚ) w, ∃ a, ι (i a) = X.char z)
    (Y : FRep L (AbsGal ℚ)) (r : Rendering v.p ι X Y)
    (k : ℕ) : ∃ d, Display X v (ι.toRingHom.comp i) k d := by
  have vp : ∀ᶠ w : FinPlace ℚ in cofinite, w.p ≠ v.p :=
    FinPlace.p_injective.tendsto_cofinite.eventually (eventually_cofinite_ne _)
  have c := r.cont.continuous_char
  -- descend by density
  have dense := PNT.FrobeniusDensity.dense_arithmetic
    (degreeOne_le_cofinite (cof.and (vp.and field)))
  have all (g) : Y.char g ∈ range i := by
    refine dense.induction ?_ (iso.isClosedEmbedding.isClosed_range.preimage c) g
    rintro _ ⟨w, ⟨hw, ne, h⟩, x,rfl⟩
    obtain ⟨z,hz⟩ := nonempty w
    obtain ⟨a,ea⟩ := h z hz
    rw [show w.loc.galMap (AbsGal.aFrob _) = w.aFrob from rfl]
    rw [FRep.char_conj]
    exact ⟨a, ι.injective (by simpa [ea] using (r.match_trace w hw ne z hz 1).symm)⟩
  have lift : ∀ g, ∃ a : integers v.Comp, i a = Y.char g := by
    intro g
    obtain ⟨a,eq⟩ := all g
    refine ⟨⟨a, ?_⟩, eq⟩
    change ‖a‖ ≤ 1
    rw [← iso.norm_map_of_map_zero (map_zero i), eq]
    exact norm_char Y r.cont g
  choose tr ht using lift
  have ct : Continuous tr := by
    rw [continuous_induced_rng, iso.isEmbedding.continuous_iff]
    exact c.congr fun g => (ht g).symm
  let q := reduce v.Comp k
  have cong (g h) (e : Y.char g = Y.char h) : q (tr g) = q (tr h) :=
    congrArg q (Subtype.ext (i.injective (by rw [ht,ht,e])))
  obtain ⟨d,de⟩ := pressing (q ∘ tr) ((isLocallyConstant_reduce _ _).comp_continuous ct)
    (fun x y => cong _ _ (Y.char_mul_comm x y))
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro even
    rw [d.even_iff, de]
    refine fun g => cong _ _ (dense.induction ?_ (isClosed_eq (c.comp continuous_inv) c) g)
    rintro _ ⟨w, ⟨hw, ne, -⟩, x,rfl⟩
    rw [show w.loc.galMap (AbsGal.aFrob _) = w.aFrob from rfl]
    rw [FRep.char_conj, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, FRep.char_conj]
    obtain ⟨z,hz⟩ := nonempty w
    have m := r.match_trace w hw ne z hz
    apply ι.injective
    have e : ι (Y.char w.aFrob) = X.char z := by simpa using m 1
    rw [e]
    simpa [even] using m (-1)
  · rw [← r.dim, Disc.small_iff, de]
    exact track Y.ρ q (i.comp (integers v.Comp).subtype)
      (i.injective.comp Subtype.val_injective) (LinearMap.trace L _) tr (fun x => (ht x).symm)
  · intro w hw ne
    rw [Disc.unram_iff, de]
    intro x hx g
    apply cong
    rw [FRep.char, map_mul, r.unram w hw ne x ((AbsGal.mem_inertia ..).mpr hx), mul_one]
    rfl
  · intro w hw ne z hz j
    refine ⟨tr (w.aFrob ^ j), ?_, ?_⟩
    · change ι (i _) = _
      rw [ht, r.match_trace w hw ne z hz j]
    · rw [Disc.sound, de]
      rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

/-!
# Vinyl after reciprocity
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

open ArithmeticGeometry.Langlands
open GlobalLanglandsGroup WeightMonodromy FRep WeilDegree _root_.Filter

variable [PeriodRings] [LocalWDData]
  [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [Backbone] [ReciprocitySpine]
  {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]

theorem rendering (p : Nat.Primes) (ι : QpBar p.val ≃+* ℂ)
    (X : URep (ZF T.K (.id ℚ))) (hR : ∀ σ, KillsReal X σ) :
    ∃ Y, Rendering p ι X Y := by
  obtain ⟨Y,hy,s⟩ := Backward.autImage ι (algebraic X hR)
  have hw : Y.HasWeight ι 0 := (s.hasWeight_iff _).mp (by simp)
  have matchWD (w) := FinMatch.toParam (K := T.K) (.id ℚ) hy hw w
  simp_rw [s.aut_eq] at matchWD
  have hp (w) (h : Good X w) : (X.toParam.locFin w).Unramified :=
    (unramified_locFin _ _).mpr ((good_iff ..).mp h)
  have good (w) (h : Good X w) (ne : w.p ≠ p) : Y.Good w := by
    have n : w.p.val ≠ p.val := fun e => ne (Subtype.ext e)
    specialize hp w h
    rw [← matchWD, WD.unramified_toParam, WD.unramified_map, hy.wd_unramified_iff n] at hp
    exact ⟨n,hp⟩
  refine ⟨Y,hy.isContinuous, s.dim.symm.trans X.dim_toParam,
    fun w h ne => (good w h ne).2, ?_⟩
  intro w h ne z hz j
  -- same roots comparison as in ThresholdProof; WD = representation
  -- here on the nose for roots, since good and away from p
  have hr : X.toParam.roots z = (Y.roots w.aFrob).map ι := by
    rw [((good_iff ..).mp h).roots_eq hz (LocPlaced.aFrob_mem _ _)]
    unfold aFrob
    rw [← Param.roots_comp]
    change (X.toParam.locFin w).roots ((ContinuousMonoidHom.inl ..) (frob _)) = _
    rw [← Param.roots_comp, (hp w h).comp_inl, ← matchWD, WD.weilPart_toParam,
      FRep.roots_toParam, WD.r_map, roots_map, hy.wd_roots_frob (good w h ne)]
    rfl
  rw [← sum_roots, roots_zpow, map_multiset_sum, ← X.char_toParam,
    ← Param.sum_roots, Param.roots_zpow, hr]
  simp [Multiset.map_map]

variable [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.Spine] [UniformModels]

theorem discsStep : Discs T.K := by
  have nonempty := nonempty_frobs T.K (.id ℚ)
  refine ⟨nonempty, ?_⟩
  intro X hR
  have cof : ∀ᶠ w in cofinite, Good X w :=
    X.toParam.eventually_goodAt.mono fun _ => (good_iff ..).mpr
  refine ⟨cof, field_exists X (thresholdStep T) hR, ?_⟩
  intro E _ _ i hi v
  obtain ⟨τ⟩ : Nonempty (PEmbedding v.p.val v.Comp) :=
    PEmbedding.nonempty_iff.mpr (by rw [v.resChar_comp])
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  obtain ⟨ι,e⟩ := exists_padic_complex_comparison (τ.1.comp (algebraMap E _)) i
  obtain ⟨Y,r⟩ := rendering T v.p ι X hR
  refine ⟨ι.toRingHom.comp τ.1, RingHom.ext e, render X nonempty cof v τ.1 τ.2 ι ?_ Y r⟩
  filter_upwards [hi] with w hw
  intro z hz
  obtain ⟨a,ha⟩ := hw z hz
  exact ⟨algebraMap E _ a, (e a).trans ha⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
