module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GeoPole
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.Reflect.ReflectAPI
public import OAI.NumberTheory.Langlands.RS.RSTemperedPoles
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.Flath
public import OAI.NumberTheory.Langlands.ArchGL.RecognizeAPI
public import OAI.NumberTheory.Langlands.RecAPI
public import OAI.NumberTheory.Langlands.RS.PairAPI
public import OAI.NumberTheory.Langlands.RS.CuspGenericity.CuspGenericAPI
public import OAI.NumberTheory.Langlands.SatakeLaw
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuPole
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CompareFE
import OAI.NumberTheory.Langlands.UCusp.GlobalLoc
import OAI.NumberTheory.Langlands.RankOne
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.BZBridge
import OAI.NumberTheory.Langlands.EulerBasic
import OAI.NumberTheory.Langlands.LocalIndependence
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.UOpsRoots
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.EulerData.Algebra

/-!
# Finish the purity theorem (P6 pu:main)

Archimedean recognition; gamma comparison plus temperedness yields
equality of factors; comparison of global functional equations yields
equality of global conductors; injectivity via poles.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open Extensions

open _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}
variable [HasCoeff K] {n m : ℕ} [NeZero n] [NeZero m]

lemma rank_one (hn : n ≤ N) : ((1 : ℕ) : ℕ∞) ≤ N :=
  (Nat.cast_le.mpr (NeZero.pos n)).trans hn

section trivial

lemma trivial_center [HasFlath] (v : Place F) :
    ((UCusp.trivial F).loc v).central = 1 := by
  rw [UCusp.central_loc, UCusp.central_trivial]
  rfl

lemma trivial_loc [HasFlath] (v : Place F) :
    (UCusp.trivial F).loc v = HilbDual.trivial := by
  let x := (UCusp.trivial F).loc v
  obtain ⟨a,ha⟩ := exists_ne (0 : x.rep)
  let T := HilbRep.trivial (MGL 1 v.Comp)
  have hu : T.Unitary := HilbRep.trivial_unitary
  have hi : T.Irred := HilbRep.trivial_irred
  apply HilbDual.eq_of_isIso
  refine HilbRep.IsIso.trans ?_ (HilbRep.isIso_rep_mkDual hu hi)
  have : Nontrivial T := hi.nontrivial
  obtain ⟨b,hb⟩ := (NormedSpace.sphere_nonempty (x := (0 : T))).mpr (norm_nonneg a)
  rw [Metric.mem_sphere, dist_zero_right] at hb
  refine HilbRep.isIso_of_coeff x.unitary hu x.irred hi (y := b) ha (fun g ↦ ?_)
  rw [show T.ρ g b = b from rfl, ← MGL.scalar_det_fin_one g, x.ρ_scalar,
      show x.central = 1 from trivial_center v]
  change inner ℂ a ((1 : ℂ) • a) = _
  rw [one_smul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hb]

lemma trivial_finite [HasFlath] [HasNonarchAdmissibility] (v : FinPlace F) :
    ((UCusp.trivial F).loc (.finite v)).toIrr = .ofChar 1 :=
  (BZ.Irr.eq_ofChar_iff ..).mpr ⟨rfl, (HilbDual.central_toIrr _).trans (trivial_center _)⟩

open URep.Class in
omit [FullLocal K] in
lemma trivial_coeff [HasPicard K] (hw : WeakCorrTo K ι N) (ht : TwistTo K ι N)
    (h : ((1 : ℕ) : ℕ∞) ≤ N) : coeff K ι (UCusp.trivial F) = 1 := by
  apply char_injective
  funext z
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp
    (((coeff K ι (UCusp.trivial F)).card_roots z).trans (hw.dim h _))
  have he := ht.det h (UCusp.trivial F) z
  rw [← prod_roots, hx, Multiset.prod_singleton, UCusp.central_trivial] at he
  rw [char_one, ← sum_roots, hx, Multiset.sum_singleton, he]
  rfl

end trivial

section arch

open ArchGL

lemma findArch [FullLocalLaws K] [HasPicard K] [HasFlath] [RS.CuspGenericity F] [Recognition]
    (hw : WeakCorrTo K ι N) (ht : TwistTo K ι N) (hg : GammaLaw K ι N) :
    FindArch K ι N := by
  intro n _ hn π v P
  apply Recognition.of_gamma
  · exact (HilbRep.generic_arch _).mp (RS.CuspGenericity.generic (NeZero.pos n) π _)
  · exact (coeff _ _ _).unitary_toParam.comp _
  · rw [Param.dim_comp, URep.Class.dim_toParam, hw.dim hn]
  · intro χ hχ s
    have h := hg.arch hn (rank_one hn) π (UCusp.trivial F) v χ hχ s
    rwa [trivial_loc, trivial_coeff hw ht (rank_one hn), mul_one,
      Param.comp_locInf _ _ P] at h

variable [Correspondence]
  (hd : FindDict K ι N) (ha : FindArch K ι N)

include ha

lemma arch_eq (hn : n ≤ N) (π : UCusp F n) (v : InfinitePlace F) (P : Prolong K ι v) :
    (coeff K ι π).toParam.comp P.locInf = (π.loc (.infinite v)).archParam :=
  ((Correspondence.archRec_iff ..).mp (ha hn π v P)).2.symm

include hd

lemma ramanujan : Ramanujan F N := by
  rintro n _ hn π (v | v)
  · obtain ⟨_,D⟩ := hd v (.std ..)
    exact (HilbDual.tempered_nonarch _).mpr (D.tempered (.loc hn π))
  · exact (HilbDual.tempered_arch _).mpr
      ((Correspondence.archRec_iff ..).mp (ha hn π v (.std ..))).1

end arch

section comparison

section
variable [HasFlath] [RS.PairTheory F] (hr : Ramanujan F N)

include hr

lemma law (hn : n ≤ N) (hm : m ≤ N) (π : UCusp F n) (τ : UCusp F m) :
    RS.PairLaw π.loc τ.loc :=
  RS.PairTheory.law _ _ (hr _ hn π) (hr _ hm τ) π.eventually_spherical τ.eventually_spherical

open scoped ComplexConjugate in
lemma satake [Satake.Law] (hn : n ≤ N) (π : UCusp F n) (v : FinPlace F)
    (hp : (π.loc v).Spherical) (z : ℂ) (hz : z ∈ (π.loc v).satake) :
    ‖z‖ = 1 := by
  have l := law hr hn hn π π
  have h (x : ℂ) (hx : x ∈ (π.loc v).satake) : ‖x‖ ≤ 1 := by
    have hxx : x * x ∈ (π.loc.pair π.loc).roots v :=
      (l.roots v hp hp).symm ▸ Multiset.mem_tensor.mpr ⟨_,hx,_,hx,rfl⟩
    by_contra! hi
    exact (l.tempered.norm_le _ _ hxx).not_gt (by rw [norm_mul]; exact one_lt_mul_of_lt_of_le hi hi.le)
  apply le_antisymm (h z hz)
  have hnz : z ≠ 0 := fun e ↦ hp.laws.zero_notMem (e ▸ hz)
  rw [← inv_le_one₀ (norm_pos_iff.mpr hnz), ← norm_inv]
  have hm : z⁻¹ ∈ (π.loc v).satake.map conj :=
    hp.laws.unitary.symm ▸ Multiset.mem_map.mpr ⟨_,hz,rfl⟩
  obtain ⟨w,hw,ew⟩ := Multiset.mem_map.mp hm
  rw [← ew, Complex.norm_conj]
  exact h w hw

end

variable (hr : Ramanujan F N) (hf : Reflect K ι N)
include hr hf

lemma pair_roots (hn : n ≤ N) (hm : m ≤ N) (π : UCusp F n) (τ : UCusp F m)
    (v : FinPlace F) :
    (coeff K ι π * coeff K ι τ).euler.roots v = (π.pair τ).roots v := by
  exact hf hn hm π τ v ((HilbDual.tempered_nonarch _).mp (hr _ hm τ v))

lemma pair_eq [ArchGL.Correspondence] [RS.StrongFE F] (ha : FindArch K ι N)
    (g : GeoPole K ι)
    (hn : n ≤ N) (hm : m ≤ N) (π : UCusp F n) (τ : UCusp F m) :
    (coeff K ι π * coeff K ι τ).euler = π.pair τ := by
  let X := coeff K ι π * coeff K ι τ
  have er := funext (pair_roots hr hf hn hm π τ)
  have ea : X.euler.arch = (π.pair τ).arch := by
    funext v
    rw [UCusp.pair, AutoFamily.pair_arch]
    dsimp only [X, URep.Class.euler]
    rw [Param.fullEuler_arch, URep.Class.toParam_mul, Param.comp_mul,
      arch_eq ha hn, arch_eq ha hm]
  obtain ⟨_, h⟩ := g.fe X
  refine EulerData.ext er ea (conductor_eq (g.cont X) h
    (RS.StrongFE.law π τ (hr _ hn π) (hr _ hm τ)).fe er ?_)
  rw [EulerData.shifts, ea]
  rfl

end comparison

public theorem finish [FullLocalLaws K] [HasPicard K]
    [HasFlath] [HasNonarchAdmissibility] [Satake.Law] [RS.CuspGenericity F]
    [ArchGL.Recognition] [ArchGL.Correspondence]
    [RS.PairTheory F] [RS.StrongFE F] [RS.TemperedPoles F]
    (hw : WeakCorrTo K ι N) (ht : TwistTo K ι N)
    (g : GeoPole K ι) (hg : GammaLaw K ι N) (hf : Reflect K ι N)
    (hd : FindDict K ι N) :
    PuOK K ι N := by
  have ha : FindArch K ι N := findArch hw ht hg
  have hr := ramanujan hd ha
  refine ⟨hr, satake hr, pair_eq hr hf ha g, arch_eq ha,
    fun hn ↦ coeff_injective g hw hr hn (pair_eq hr hf ha g hn hn), ?_⟩
  intro n _ hn π v
  have h := pair_roots hr hf (rank_one hn) hn (UCusp.trivial F) π v
  rwa [trivial_coeff hw ht (rank_one hn), one_mul, UCusp.pair, AutoFamily.pair_roots,
    trivial_finite] at h

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
