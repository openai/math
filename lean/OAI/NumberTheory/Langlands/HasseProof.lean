module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Uniqueness
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamTools
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System.Claims
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Good
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System.Target
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PureProof
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
import OAI.FieldTheory.Langlands.Fixed
import OAI.NumberTheory.Langlands.FRep.Isotypic
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.LFunctionContinuation
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Match
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Hasse–Weil, via reciprocity
-/

public section

/-!
## Reductions for Hasse–Weil
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

open FieldTheory.Langlands

open AlgebraicGeometry.Langlands.EtaleTheory _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E]
  [Cohomology] [FiniteDimensionality]
  [PeriodRings] [LocalWDData]
  (L : System F E) (σ : E →+* ℂ) (m : ℕ)
  {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)

theorem rational [NumberField E] (hc : ∀ κ : QpBar p ≃+* ℂ, L.Compatibility σ m ι κ)
    (v : FinPlace F) (n : ℕ) :
    (L.poly σ m ι v).coeff n ∈ σ.range := by
  have : Countable E := Function.Injective.countable (Module.finBasis ℚ E).equivFun.injective
  refine mem_complex_range_of_fixed σ _ fun e he => ?_
  have he' : (ι.trans e).symm.toRingHom.comp σ = ι.symm.toRingHom.comp σ :=
    RingHom.ext fun x => by
      change ι.symm (e.symm (σ x)) = _
      rw [show e.symm (σ x) = σ x from e.injective (by rw [e.apply_symm_apply, he])]
      rfl
  have h := congrArg (fun P : Polynomial ℂ => P.coeff n) ((hc (ι.trans e)).poly v)
  simp only [poly, Polynomial.coeff_map, rep, he'] at h ⊢
  exact h.symm

theorem poly_roots (v : FinPlace F) :
    L.poly σ m ι v =
    (((L.data σ m ι).roots v).map (fun x => 1 - Polynomial.C x * Polynomial.X)).prod := by
  rw [poly, WD.euler, FRep.euler_eq, data, FRep.pureData_roots, WD.eulerRoots,
    Polynomial.map_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  rfl

theorem localValue_eq (s : ℂ) :
    L.localValue σ m ι s = fun v => (L.data σ m ι).localFinite v s := by
  funext v
  rw [localValue, poly_roots, EulerData.localFinite, MerUnits.ofRoots_apply v.one_lt_q,
    Polynomial.eval_multiset_prod]
  simp


omit [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData] in
theorem _root_.OAI.NumberTheory.Langlands.EulerData.HasGrowth.summable_sub_one {D : EulerData F}
    {a : ℝ} {s : ℂ} (h : D.HasGrowth a) (hs : a + 1 < s.re) :
    Summable (fun v => ‖D.localFinite v s - 1‖) := by
  choose L hL he using fun v =>
    h.localFinite_hasSum_logTerm (show a < s.re by linarith) v
  have hz := ((h.hasSum_logTerm hs).prod_fiberwise hL).summable.norm
  refine Summable.norm ((hz.mul_left 2).of_norm_bounded_eventually ?_)
  filter_upwards [hz.tendsto_cofinite_zero.eventually (ge_mem_nhds zero_lt_one)] with v hv
  rw [← he]
  exact Complex.norm_exp_sub_one_le hv

theorem product {t : ℕ} (h : EulerData.PureLaw (L.data σ m ι) m t)
    (s : ℂ) (hs : 1 + (m:ℝ)/2 < s.re) :
    ((L.data σ m ι).L.ord s = 0) ∧
    Summable (fun v => ‖L.localValue σ m ι s v - 1‖) ∧
    HasProd (L.localValue σ m ι s) ((L.data σ m ι).L s) := by
  have hs' : ((m:ℤ):ℝ)/2 + 1 < s.re := by rwa [add_comm, Int.cast_natCast]
  rw [localValue_eq]
  exact ⟨h.continuation.ord_L h.growth hs', h.growth.summable_sub_one hs',
    h.continuation.hasProd h.growth hs'⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands.EtaleTheory FRep

variable [Cohomology] [FiniteDimensionality]
  {F E : Type} [Field F] [NumberField F] [Field E]
  {p : ℕ} [Fact p.Prime] (j : E →+* QpBar p) (m : ℕ)
  (ι : QpBar p ≃+* ℂ)

private theorem tens_copies (P : Piece F E) :
    ∃ n, (P.tens j m).Iso ((P.Y.rep p m).copies n) :=
  ⟨_, (tensor_comm ..).trans (trivial_tensor ..)⟩

theorem Piece.weight [GlobalPure] (P : Piece F E) : (P.V j m).HasWeight ι m := by
  obtain ⟨n,e⟩ := tens_copies j m P
  rw [V, averageRange]
  refine HasWeight.sub (e.hasWeight_iff.mpr (hasWeight_pi.mpr fun _ => ?_)) _
  filter_upwards [GlobalPure.pure P.Y p m] with v hv
  simpa only [Int.cast_natCast] using hv ι

theorem Piece.geometric [PeriodRings] [GeoAPI] [GlobalGeometric] (P : Piece F E) :
    (P.V j m).Geometric := by
  obtain ⟨n,e⟩ := tens_copies j m P
  rw [V, averageRange]
  exact Geometric.sub (e.geometric_iff.mpr
    (geometric_pi_iff.mpr fun _ => GlobalGeometric.geometric P.Y p m)) _

namespace System

-- Argument order as rep.
theorem weight [GlobalPure] (L : System F E) (σ : E →+* ℂ) (m : ℕ)
    (ι : QpBar p ≃+* ℂ) : (L.rep σ m ι).HasWeight ι m :=
  hasWeight_pi.mpr fun _ => Piece.weight ..

theorem geometric [PeriodRings] [GeoAPI] [GlobalGeometric]
    (L : System F E) (σ : E →+* ℂ) (m : ℕ) (ι : QpBar p ≃+* ℂ) :
    (L.rep σ m ι).Geometric :=
  geometric_pi_iff.mpr fun _ => Piece.geometric ..

end System
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

/-!
## Hasse–Weil witnesses

One normalized parameter works in every characteristic,
its dual for the dual system.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

open Langlands

open AlgebraicGeometry.Langlands.EtaleTheory _root_.NumberField Langlands.GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData]
  {F E : Type} [Field F] [NumberField F] [Field E] {e : ClosureHom ℚ F}
  {L : System F E} {σ : E →+* ℂ} {m : ℕ}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {P : Param (ZF K e)}

variable (L σ m ι P) in
structure Witness : Prop where
  unitary : P.Unitary
  dim : P.dim = (L.rep σ m ι).dim
  satake : Satake ι (L.rep σ m ι) (P.twist (-(m:ℂ)/2))
  image : UnitaryImage (L.rep σ m ι) ι m P
  finite (v) : FiniteCert ι v ((L.rep σ m ι).wd v) ((P.locFin v).twist (-(m:ℂ)/2))
  infinite (v) : (L.blocks σ m ι v).map HodgeBlock.arch =
    ((P.locInf v).twist (-(m:ℂ)/2)).archBlocks
  presents (v) :
    HodgeBlock.Presents (L.blocks σ m ι v) (absDegree v.Comp) m
      ((L.rep σ m ι).archHT ι v) ((L.rep σ m ι).plusDim v)
  support : (Function.support fun v => ((L.rep σ m ι).wd v).artin).Finite

namespace Witness

variable {q : ℕ} [Fact q.Prime] {κ : QpBar q ≃+* ℂ}

set_option backward.isDefEq.respectTransparency.types false in
omit [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData] in
theorem _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock.arch_injective : Function.Injective HodgeBlock.arch := by
  intro a b h
  cases a <;> cases b <;> simp [HodgeBlock.arch] at h ⊢
  · obtain ⟨h,rfl⟩ := h
    constructor
    · rfl
    · exact Function.LeftInverse.injective (HodgeBlock.switch_switch _) h
  · obtain ⟨h,r⟩ := h
    norm_cast at r
    have := congrArg Subtype.val h
    simp at this
    omega
  · norm_cast at h; omega

theorem compat (h : Witness L σ m ι P) (g : Witness L σ m κ P) :
    L.Compatibility σ m ι κ := by
  have d : L.data σ m ι = L.data σ m κ := by
    have := congrArg (EulerData.translate · (-((m:ℂ)/2)))
      (h.image.translate.trans g.image.translate.symm)
    simpa [data, EulerData.translate_translate] using this
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, d⟩
  · exact WD.cl_eq_iff.mp (((h.finite v).wd_iff _).mpr rfl |>.trans
      (((g.finite v).wd_iff _).mpr rfl).symm)
  · exact (h.finite v).artin.trans (g.finite v).artin.symm
  · rw [poly_roots, poly_roots, d]
  · exact Multiset.map_injective HodgeBlock.arch_injective
      ((h.infinite v).trans (g.infinite v).symm)

open scoped ComplexConjugate

theorem satake_dual [GlobalTrace] [LocCompatible K]
    (h : Witness L σ m ι P) :
    Satake ι (L.dual.rep σ m ι) (P.dual.twist (-(m:ℂ)/2)) := by
  filter_upwards [h.satake, L.good_dual σ m ι ι] with v hv hdual
  rw [hdual, ← hv, Param.gFrobRoots_twist, Param.gFrobRoots_twist,
    Param.gFrobRoots, Param.roots_dual_eq, h.unitary.roots_inv, Param.gFrobRoots,
    Multiset.map_map, Multiset.map_map]
  congr 1
  funext z
  simp only [Function.comp_apply, map_mul, ← Complex.exp_conj, map_neg, map_div₀,
    map_ofNat, map_natCast, Complex.conj_ofReal]

theorem weil_of_dual (h : Witness L σ m ι P) (g : Witness L.dual σ m ι P.dual)
    (hs : L.SelfDual → Witness L.dual σ m ι P) :
    L.HasseWeil σ m ι := by
  have hsd (hl : L.SelfDual) : L.completion σ m ι = L.dual.completion σ m ι :=
    h.image.lambda.trans (hs hl).image.lambda.symm
  refine ⟨h.image.pure, h.support, L.product σ m ι h.image.pure, ?_, hsd⟩
  obtain ⟨ε,a,b⟩ := h.image.fe (t := m+1) g.image (by push_cast; ring)
  refine ⟨ε,a,b,fun hl => MerUnits.norm_sign_of_reflect ((m:ℂ)+1)
    (A := L.dual.completion σ m ι) ?_⟩
  exact (hsd hl).symm.trans b

variable [GeoAPI] [GlobalGeometric] [GlobalPure]
  [FiniteTransfer] [FinMatch K] [ArchMatch K] [Weak K] [ArchAPI K]
  [LiftAPI K] [SatakeAPI K] [ParameterRH K] [LocSM1 K] [LocCompatible K]

variable (K e) in
theorem exists_witness : ∃ P : Param (ZF K e), Witness L σ m ι P := by
  let := pureBridge K
  let A := aut K e ι (L.rep σ m ι)
  let P := A.twist (((m:ℤ):ℂ)/2)
  have hg := L.geometric σ m ι
  have hw := L.weight σ m ι
  have h : Satake ι _ A := (Weak.lift K e ι hg).satake
  obtain ⟨ha,hs⟩ := ArchMatch.spec (K := K) e hg hw
  have untwist : P.twist (-(m:ℂ)/2) = A := by simp [P, neg_div]
  exact ⟨P, {
    satake := untwist.symm ▸ h
    unitary := (h.hasWeight_iff _).mpr hw
    dim := by simpa [P] using h.dim
    image := h.image hg hw
    finite v := by rw [← Param.locFin_twist, untwist]; exact finiteCert hg hw v
    infinite v := by
      rw [← Param.locInf_twist, untwist]
      exact (hodge_present v ha hs h.dim).2
    presents v := (hodge_present v ha hs h.dim).1
    support := support_finite K hg hw
  }⟩

variable [HasCoeff K] [ParamCorr K] [Corr K] [IsobarSatake] [Uniqueness]

theorem of_satake (u : P.Unitary) (h : Satake ι (L.rep σ m ι) (P.twist (-(m:ℂ)/2))) :
    Witness L σ m ι P := by
  obtain ⟨Q, g⟩ := exists_witness (L := L) (σ := σ) (m := m) (ι := ι) K e
  suffices P = Q from this.symm ▸ g
  apply Uniqueness.unitary u g.unitary
  filter_upwards [h, g.satake] with v a b
  have s := a.trans b.symm
  rw [Param.gFrobRoots_twist, Param.gFrobRoots_twist] at s
  exact Multiset.map_injective (mul_right_injective₀ (Complex.exp_ne_zero _)) s

variable [GlobalTrace]

theorem switch (κ : QpBar q ≃+* ℂ) (h : Witness L σ m ι P) : Witness L σ m κ P := by
  apply of_satake h.unitary
  filter_upwards [h.satake, L.good_roots σ m ι κ] with _ ha hb using ha.trans hb

theorem weil [ComponentTrace] (h : Witness L σ m ι P) : L.HasseWeil σ m ι :=
  h.weil_of_dual (of_satake h.unitary.dual h.satake_dual) fun hl =>
    of_satake h.unitary (h.satake.of_char (L.char_V_selfDual _ _ hl).symm)

theorem realization [NumberField E] [PeriodRingFacts] [HodgeTrace] [GlobalHodge]
    (h : Witness L σ m ι P) : L.Realization σ m ι where
  geometric := L.geometric σ m ι
  weight := L.weight σ m ι
  ht_hodge _ _ := L.ht_hodge ..
  presents := h.presents
  rational := L.rational σ m ι (fun κ => h.compat (h.switch κ))

end Witness

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

/-!
## Proof from reciprocity, parameter and cohomology inputs
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System

open AlgebraicGeometry.Langlands.EtaleTheory _root_.NumberField GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData]
  {F E : Type} [Field F] [NumberField F] [Field E] {e : ClosureHom ℚ F}
  {L : System F E} {σ : E →+* ℂ} {m : ℕ}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {P : Param (ZF K e)}

variable {A : Isobar F}

theorem Witness.matches_of (h : Witness L σ m ι P)
    (hm : A.params = P.locFamily) : L.Matches σ m ι A where
  finite v := by rw [hm]; exact ((h.finite v).wd_iff _).mpr rfl
  infinite v := by rw [hm]; exact h.infinite v

variable [HasCoeff K] [ParamCorr K] [Corr K] [IsobarSatake] [Uniqueness]

theorem Witness.matches_iff (h : Witness L σ m ι P) :
    L.Matches σ m ι A ↔ A.globalParam K e = P := by
  obtain ⟨B,rfl⟩ := Isobar.exists_globalParam h.unitary
  have hB := ParamCorr.params K e B
  constructor
  · intro hm
    have hf (v) : B.params.finite v = A.params.finite v := by
      rw [hB]
      exact Param.twist_injective _ (((h.finite v).wd_iff _).mp (hm.finite v))
    rw [Uniqueness.of_finite hf]
  · intro he
    exact h.matches_of (by rw [ParamCorr.params K e A, he])

variable [GeoAPI] [GlobalGeometric] [GlobalPure]
  [FiniteTransfer] [FinMatch K] [ArchMatch K] [Weak K] [ArchAPI K]
  [LiftAPI K] [SatakeAPI K] [ParameterRH K] [LocSM1 K] [LocCompatible K]
variable [GlobalTrace] [NumberField E] [PeriodRingFacts] [HodgeTrace] [GlobalHodge]

theorem Witness.parameter (h : Witness L σ m ι P) : L.ParameterClaim σ m ι where
  realization := h.realization
  compatible κ := h.compat (h.switch κ)
  isobar := by
    obtain ⟨A,ha⟩ := Isobar.exists_globalParam h.unitary
    exact ⟨A, h.matches_iff.mpr ha, fun _ hb =>
      Isobar.globalParam_injective K e ((h.matches_iff.mp hb).trans ha.symm)⟩
  rank A ha := by rw [← Isobar.dim K e A, h.matches_iff.mp ha, h.dim]
  tempered A ha := by
    rw [ParamCorr.params K e, h.matches_iff.mp ha]
    exact ⟨fun _ => h.unitary.comp _, fun _ => h.unitary.comp _⟩
  agree _ ha _ _ κ := (h.switch κ).matches_iff.mpr (h.matches_iff.mp ha)

variable [ComponentTrace]
variable (K)
include K

theorem fullClaim : L.FullClaim σ m ι := by
  let e := ClosureHom.of (algebraMap ℚ F)
  obtain ⟨P,h⟩ := Witness.exists_witness (L := L) (σ := σ) (m := m) (ι := ι) K e
  refine ⟨h.parameter, h.weil, fun A ha => ?_⟩
  rw [ParamCorr.params K e, h.matches_iff.mp ha]
  refine ⟨h.image.law.central.continuation, ?_⟩
  simpa [completion, data, neg_div] using h.image.lambda

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
