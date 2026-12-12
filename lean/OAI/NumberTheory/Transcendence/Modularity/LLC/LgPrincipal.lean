module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgSpectrum
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FGlue
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Spec

open Nat (Primes)
open Arith Arith.Local Matrix GLq

/-- Common inputs for the local calculations; a single assembly node for convenience. -/
class Kit : Prop where
  packets : Packets
  mult : Multiplicity
  level : HLevel
  near : Nearby
  glue : SSFGlue
  defn : Definite.Theory
  jl : JLSingle
  cl : Classify
  sph : GLq.Spherical
  read : Readout
  fin : EtFinite
  cont : EtCellContinuous.{0}
  dens : FrobeniusDensity
  bridge : EtBridge
  res : ResKit

theorem Kit.assemblyStep [Packets] [Multiplicity] [HLevel] [Nearby] [SSFGlue]
    [Definite.Theory] [JLSingle] [Classify] [GLq.Spherical] [Readout]
    [EtFinite] [EtCellContinuous.{0}] [FrobeniusDensity]
    (hb : EtBridge) (hr : ResKit) : Kit := by
  constructor <;> assumption

attribute [scoped instance] Kit.packets Kit.mult Kit.level Kit.near Kit.glue Kit.defn
  Kit.jl Kit.cl Kit.sph Kit.read Kit.fin Kit.cont Kit.dens

lemma exists_spec [Kit] (p) : Nonempty (Spec p) :=
  let ⟨P,⟨C⟩⟩ := Kit.bridge p
  ⟨⟨P,C⟩⟩

variable {p q : Primes}

lemma hasDefinite [Definite.Theory] (q : Primes) : Nonempty (Definite {q}) :=
  Definite.Theory.nonempty (by simp)

abbrev MS (p : Primes) (f : NF 0) (q : Primes) (n : ℕ) :=
  (SSRep p q n).mult (f.away {q})

def tubeM (h : q ≠ p) (f : NF 0) (n : ℕ) : (MD p f q n).Hom' (MS p f q n) :=
  Rep.multMap (tubeRes h n) (Rep.Hom'.id' _)

lemma tubeM_apply (h : q ≠ p) (f : NF 0) (n : ℕ) (L x) :
    tubeM h f n L x = tubeRes h n (L x) := rfl

variable (S : Spec p)

section ps

variable [Kit] (h : q ≠ p) {f : NF 0} {α β : GLq.X q} (hps : IsPS (f.loc q) α β)
include h hps

lemma ps_ss (n : ℕ) : Subsingleton (MS p f q n) := by
  obtain ⟨D⟩ := hasDefinite q
  exact not_nontrivial_iff_subsingleton.mp
    (mt ((SSFGlue.stalks p q h n).support D f)
      (not_nontrivial_iff_subsingleton.mpr (JLSingle.ps D hps)))

lemma ps_ord {n} (hn : 0 < n) {v} (hv : v ∈ (Doub f q).Fixed (Kp q n)) (x) :
    S.realize f q v x ∈ ordSpan p q n := by
  obtain ⟨L,rfl⟩ := S.exists_recover f q n hv
  rw [realize_recover]
  exact Nearby.ord h hn _ (DFunLike.congr_fun ((ps_ss h hps n).allEq (tubeM h f n L) 0) x)

end ps

def label (q : Primes) (σ : GQp q) : ℚ_[q]ˣ := unitIn q ((cyc q σ)⁻¹)

lemma gal_ord {n y} (hy : IsOrdVec p q n y) {σ} (hσ : σ ∈ inertia q) :
    (H p).ρ (1, loc q σ) y = (Hlocal p q).ρ (d q (label q σ)) y :=
  hy.inertia hσ _ (by
    change (unitIn q (cyc q σ)).val * _ = 1
    rw [label, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; rfl)

lemma gal_ordSpan {n y} (hy : y ∈ ordSpan p q n) {σ} (hσ : σ ∈ inertia q)
    (hd : d q (label q σ) ∈ Kp q n) :
    (H p).ρ (1, loc q σ) y = y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,k,rfl⟩ := hy
    change (H p).ρ _ ((H p).ρ (GLAd.single q k,1) z) = _
    have hc : Commute ((H p).ρ (1,loc q σ)) ((H p).ρ (GLAd.single q k,1)) :=
      Commute.map (by simp [Commute, SemiconjBy]) _
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, gal_ord hz hσ,
      (Rep.mem_Fixed _).mp hz.fixed _ hd]
    rfl
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, hx]

section ps

variable [Kit] (h : q ≠ p) {f : NF 0} {α β : GLq.X q} (hps : IsPS (f.loc q) α β)
include h hps

lemma ps_ker : ∃ n : ℕ, ∀ σ ∈ inertia q, d q (label q σ) ∈ Kp q n →
    (S.rho f).loc q σ = 1 := by
  have := (f.hasFactor q).ai.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : f.loc q)
  obtain ⟨n,hn,hvn⟩ := depth f q v
  refine ⟨n, fun σ hσ hd => Units.ext (Matrix.toLin'.injective (LinearMap.ext fun a => ?_))⟩
  rw [toLin'_apply, toLin'_apply, Units.val_one, one_mulVec]
  apply outer_injective hv
  apply (S.realize f q).injective
  refine DFunLike.ext _ _ fun x => ?_
  rw [← rot_outer]
  change S.realize f q (rot (S.rho f (loc q σ)).val _) x = _
  rw [← gal_realize]
  exact gal_ordSpan (S.ps_ord h hps hn (doub_fixed_outer f q hvn a) x) hσ hd

lemma ps_finite : ((S.rho f).loc q '' (inertia q : Set (GQp q))).Finite := by
  obtain ⟨n, hn⟩ := S.ps_ker h hps
  rw [Set.image_eq_range]
  change (Set.range fun x : inertia q => (S.rho f).loc q x).Finite
  apply IsLocallyConstant.range_finite
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  let φ (y : inertia q) := d q (label q (y*x⁻¹ : inertia q))
  have hc : Continuous φ :=
    (G2.continuous_d _).comp ((continuous_unitIn q).comp ((continuous_cyc q).comp
      (continuous_subtype_val.comp (continuous_id.mul_const _))).inv)
  filter_upwards [hc.continuousAt.eventually
    ((isOpen_Kp q n).mem_nhds (show φ x ∈ Kp q n by simp [φ, label]))] with y hy
  have e := hn _ (y*x⁻¹).property hy
  rwa [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_eq_one] at e

lemma ps_comm {σ} (hσ : σ ∈ inertia q) (τ) :
    Commute ((S.rho f).loc q τ) ((S.rho f).loc q σ) := by
  obtain ⟨n, hn⟩ := S.ps_ker h hps
  have hi : τ * σ * (σ*τ)⁻¹ ∈ inertia q := by
    rw [mul_inv_mem_inertia_iff, map_mul, map_mul]
    rw [← ker_residueAction, MonoidHom.mem_ker] at hσ
    rw [hσ, one_mul, mul_one]
  have e := hn _ hi (by simp [label, mul_comm (cyc q σ)])
  rwa [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul] at e

end ps

section

variable [Packets] (f : NF 0) (r : Pair)

def rowProj : (ad p).Hom' f.gl := ∑ i, r i • S.proj f i

lemma rowProj_apply (x) : S.rowProj f r x = ∑ i, r i • S.proj f i x := by
  rw [rowProj, Representation.IntertwiningMap.sum_apply]; rfl

lemma rowProj_basis (a x) :
    S.rowProj f r (S.basis f a x) = (r ⬝ᵥ a) • x := by
  rw [rowProj_apply, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [proj_basis, mul_smul]

lemma rowProj_gal {σ b} (e : r ᵥ* (S.rho f σ).val = b • r) (x) :
    S.rowProj f r ((H p).ρ (1,σ) x) = (b : ℂ) • S.rowProj f r x := by
  rw [rowProj_apply, rowProj_apply, Finset.smul_sum]
  simp_rw [S.proj_gal, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_smul, ← smul_eq_mul, show b • r j = (b • r) j from rfl, ← e, vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => (mul_smul ..).symm

end

lemma ord_detect {π : Rep ℂ (GLq q)} (L : (Hlocal p q).Hom' π)
    {n x} (hx : x ∈ ordSpan p q n) (hn : L x ≠ 0) :
    ∃ y, IsOrdVec p q n y ∧ L y ≠ 0 := by
  by_contra! h
  apply hn
  clear hn
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,k,rfl⟩ := hx
    rw [L.map_ρ, h y hy, map_zero]
  | zero => rw [map_zero]
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

lemma map_upInv {π τ : Rep ℂ (GLq q)} (L : π.Hom' τ) (n x) :
    L (upInv q n π x) = upInv q n τ (L x) := by
  rw [upInv, upInv, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => L.map_ρ ..)

section ps

variable [Kit] (h : q ≠ p) {f : NF 0} {α β : GLq.X q} (hps : IsPS (f.loc q) α β)
include h hps

lemma ps_row_detect {r : Pair} (hr : r ≠ 0) :
    ∃ n y, IsOrdVec p q n y ∧ S.rowProj f r y ≠ 0 := by
  have := (f.hasFactor q).ai.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : f.loc q)
  obtain ⟨n,hn,hvn⟩ := depth f q v
  have := (f.away_ai {q}).nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : f.away {q})
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by by_contra! ht; exact hr (funext ht)
  have ho := S.ps_ord h hps hn (doub_fixed_outer f q hvn (Pi.single i 1)) x
  refine ⟨n, ord_detect ((S.rowProj f r).pull (GLAd.single q)) ho ?_⟩
  change S.rowProj f r _ ≠ _
  rw [outer_realize, rowProj_basis, dotProduct_single, mul_one]
  refine smul_ne_zero hi fun e => ?_
  have he := part_mem_space f _ (liftA_space f q x v)
  rw [e, map_zero] at he
  exact (map_ne_zero_iff _ (liftA_injective f q hx)).mpr hv he.symm

lemma ps_pair {σ} (hσ : σ ∈ inertia q) {a b : ℂ} {r : Pair} (hr : r ≠ 0) (ha : a ≠ 0)
    (hF : r ᵥ* ((S.rho f).loc q (Frob q)).val = a • r)
    (hI : r ᵥ* ((S.rho f).loc q σ).val = b • r) :
    a = α (πq q) ∧ b = α (label q σ) ∨ a = β (πq q) ∧ b = β (label q σ) := by
  obtain ⟨n,y,hy,hn⟩ := S.ps_row_detect h hps hr
  obtain ⟨L,hL⟩ := (f.hasFactor q).exists_detect hn
  let M : (Hlocal p q).Hom' (f.loc q) := L.comp' ((S.rowProj f r).pull (GLAd.single q))
  have hm {τ z} (hτ : r ᵥ* ((S.rho f).loc q τ).val = z • r) :
      M ((H p).ρ (1,loc q τ) y) = (z : ℂ) • M y := by
    change L (S.rowProj f r _) = _
    rw [S.rowProj_gal _ _ (σ := loc q τ) hτ, map_smul]
    rfl
  have hmF : upInv q n (f.loc q) (M y) = a⁻¹ • M y := by
    rw [eq_comm, inv_smul_eq_iff₀ ha, ← map_smul, ← hm hF, ← map_upInv]
    exact congrArg M hy.frob
  have hmI : (f.loc q).ρ (d q (label q σ)) (M y) = b • M y := by
    rw [← M.map_ρ, ← gal_ord hy hσ]
    exact hm hI
  simpa using Readout.upInv_spec (f.generic q) hps (M.mem_Fixed hy.fixed) hL
    (inv_ne_zero ha) hmF _ hmI

end ps

/-! ## Extracting simultaneous eigenvalues -/

abbrev GL2 := GL (Fin 2) ℂ

def Root (A : GL2) (x : ℂ) : Prop :=
  x^2 - A.val.trace * x + A.val.det = 0

namespace Root

variable {A : GL2} {x y : ℂ}

lemma det_iff : Root A x ↔ (A.val - x • (1 : Mat)).det = 0 := by
  have : (A.val - x • (1 : Mat)).det =
      x^2 - A.val.trace * x + A.val.det := by
    simp [det_fin_two, Matrix.trace]; ring
  rw [this]; rfl

lemma col : Root A x ↔ ∃ v ≠ 0, A.val *ᵥ v = x • v := by
  simp only [det_iff, ← exists_mulVec_eq_zero_iff, sub_mulVec, smul_mulVec, one_mulVec,
    sub_eq_zero]

lemma row : Root A x ↔ ∃ v ≠ 0, v ᵥ* A.val = x • v := by
  simp only [det_iff, ← exists_vecMul_eq_zero_iff, vecMul_sub, vecMul_smul, vecMul_one,
    sub_eq_zero]

lemma ne (h : Root A x) : x ≠ 0 := by
  rintro rfl
  exact (show A.val.det ≠ 0 from (GeneralLinearGroup.det A).ne_zero) (by simpa [Root] using h)

lemma exists' (A : GL2) : ∃ x, Root A x := by
  obtain ⟨x,h⟩ := Module.End.exists_eigenvalue (vecMulLinear A.val)
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  exact ⟨x,row.mpr ⟨v,hv.2,hv.apply_eq_smul⟩⟩

lemma trace (h : Root A x) (hd : A.val.det = x * y) : A.val.trace = x + y := by
  apply mul_left_cancel₀ h.ne
  unfold Root at h
  linear_combination hd - h

lemma trace_eq {B : GL2} (h : Root A x) (h' : Root B x)
    (hd : A.val.det = B.val.det) : A.val.trace = B.val.trace := by
  apply mul_left_cancel₀ h.ne
  unfold Root at h h'
  linear_combination hd - h + h'

lemma trace_of_allowed (h : ∀ z, Root A z → z = x ∨ z = y)
    (hd : A.val.det = x * y) : A.val.trace = x + y := by
  obtain ⟨z,hz⟩ := exists' A
  rcases h z hz with rfl|rfl
  · exact hz.trace hd
  · rw [add_comm]
    exact hz.trace (hd.trans (mul_comm ..))

lemma det_of_allowed (h : ∀ z, Root A z → z = x ∨ z = y)
    (hd : A.val.trace^2 ≠ 4 * A.val.det) : A.val.det = x * y := by
  obtain ⟨z,hz⟩ := exists' A
  have hw : Root A (A.val.trace - z) := by
    unfold Root at *
    linear_combination hz
  have hne : A.val.trace - z ≠ z := by
    intro e
    apply hd
    unfold Root at hz
    linear_combination (A.val.trace - 2*z)*e - 4*hz
  have he : A.val.det = z * (A.val.trace - z) := by
    unfold Root at hz; linear_combination hz
  rcases h z hz with rfl|rfl
  · exact he.trans (congrArg _ ((h _ hw).resolve_left hne))
  · rw [mul_comm]
    exact he.trans (congrArg _ ((h _ hw).resolve_right hne))

lemma common {F : GL2} (h : Root A x) (hc : Commute F A) :
    ∃ a : ℂ, ∃ r : Pair, r ≠ 0 ∧ r ᵥ* A.val = x • r ∧ r ᵥ* F.val = a • r := by
  let V := Module.End.eigenspace (vecMulLinear A.val) x
  have mem (v) : v ∈ V ↔ v ᵥ* A.val = x • v := Module.End.mem_eigenspace_iff
  have : Nontrivial V := by
    obtain ⟨r,hr,e⟩ := row.mp h
    exact ⟨⟨⟨r,(mem r).mpr e⟩,0,fun hz => hr (congrArg Subtype.val hz)⟩⟩
  let L : Module.End ℂ V := (vecMulLinear F.val).restrict (by
    intro v hv
    rw [mem] at *
    rw [vecMulLinear_apply, vecMul_vecMul, ← Units.val_mul, hc.eq, Units.val_mul,
      ← vecMul_vecMul, hv, smul_vecMul])
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue L
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  exact ⟨a,v,fun e => hv.2 (Subtype.ext e), (mem _).mp v.property,
    congrArg Subtype.val hv.apply_eq_smul⟩

end Root

lemma row_zpow {F : GL2} {a : ℂ} {r : Pair} (ha : a ≠ 0)
    (h : r ᵥ* F.val = a • r) (n : ℤ) :
    r ᵥ* (F ^ n).val = (a ^ n) • r := by
  have hi : r ᵥ* (F⁻¹).val = a⁻¹ • r := by
    rw [eq_comm, inv_smul_eq_iff₀ ha, ← smul_vecMul, ← h, vecMul_vecMul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add, zpow_add₀ ha, zpow_one, zpow_one, Units.val_mul, ← vecMul_vecMul,
      ih, smul_vecMul, h, mul_smul]
  | pred i ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_add₀ ha, zpow_neg_one, zpow_neg_one, Units.val_mul,
      ← vecMul_vecMul, ih, smul_vecMul, hi, mul_smul]

lemma row_factors {F I : GL2} (hc : Commute F I) (n : ℤ) {z}
    (hz : Root (F ^ n * I) z) :
    ∃ (a b : ℂ), ∃ r : Pair, r ≠ 0 ∧ r ᵥ* F.val = a • r ∧ r ᵥ* I.val = b • r ∧
      a ≠ 0 ∧ z = a ^ n * b := by
  obtain ⟨a,r,hr,hz,hF⟩ := hz.common (((Commute.refl F).zpow_right n).mul_right hc)
  have ha := (Root.row.mpr ⟨r,hr,hF⟩).ne
  have hn : a ^ n ≠ 0 := zpow_ne_zero _ ha
  refine ⟨a,(a ^ n)⁻¹ * z,r,hr,hF, ?_, ha, (mul_inv_cancel_left₀ hn z).symm⟩
  rw [eq_comm, mul_smul, inv_smul_eq_iff₀ hn, ← smul_vecMul, ← row_zpow ha hF,
    vecMul_vecMul, ← Units.val_mul, hz]

lemma prime_eq_pi : primeElt q = πq q := Units.ext (by simp)

/-- At every element over a local Artin symbol, either parameter
is allowed; there are no other eigenvalues. -/
lemma ps_allowed [Kit] (h : q ≠ p) {f : NF 0} {α β : GLq.X q}
    (hps : IsPS (f.loc q) α β) {x g} (hg : IsArt q x g) (z)
    (hz : Root ((S.rho f).loc q g) z) : z = α x ∨ z = β x := by
  obtain ⟨n,i,hi,rfl,rfl⟩ := (isArt_iff_exists x g).mp hg
  rw [map_mul, map_zpow] at hz
  obtain ⟨a,b,r,hr,hF,hI,ha,rfl⟩ := row_factors (S.ps_comm h hps hi _) n hz
  rcases S.ps_pair h hps hi hr ha hF hI with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; rw [map_mul, map_zpow, prime_eq_pi, label]
  · right; rw [map_mul, map_zpow, prime_eq_pi, label]

/-! ## Expected determinant and its local formula -/

lemma coord_cyc (σ) : Ifd.coord q (cycHat σ) = cycQ q σ := Units.ext (by rw [Ifd.val_coord, cycHat_apply])

lemma uq_eq : uq q = unitIn q := DFunLike.ext _ _ fun _ => Units.ext (by rw [val_uq, val_unitIn])

lemma up_eq : GLq.up q = unitPart q := by
  refine DFunLike.ext _ _ fun x => unitIn_injective q ?_
  rw [unitIn_unitPart, ← uq_eq, uq_up, prime_eq_pi, ordq_def]

lemma cyc_art_unit {x g} (hg : IsArt q x g) :
    (cycHat (loc q g))⁻¹ = Ifd.unit (Ifd.single q x) := by
  have he (r : Primes) : Ifd.coord r ((cycHat (loc q g))⁻¹) =
      Ifd.coord r (Ifd.unit (Ifd.single q x)) := by
    rw [map_inv, coord_cyc]
    rcases eq_or_ne q r with rfl|hne
    · rw [cycQ_loc, ((isArt_iff _ _).mp hg).2, inv_inv, Ifd.coord_unit_single, up_eq]
    apply injective_uq
    rw [Ifd.coord_unit, show Ifd.single q x r = 1 from R.single_ne Ostar hne.symm x, one_mul,
      map_inv, Units.ext_iff, Units.val_inv_eq_inv_val, val_uq, hg.cycQ_ne hne, Ifd.val_rat,
      Ifd.abs_single, Units.val_zpow_eq_zpow_val, prime_val, Rat.cast_zpow, Rat.cast_natCast,
      zpow_neg, ordq_def]
  exact Units.ext (funext fun r => by simpa only [Ifd.val_coord] using congrArg Units.val (he r))

def expected (p : Primes) (f : NF 0) : GQ →* ℂ where
  toFun σ :=
    f.central (Ifd.incl ((cycHat σ)⁻¹)) *
    ιp p (algebraMap ℚ_[p] (Qpbar p) (unitIn p (cycQ p σ)).val)
  map_one' := by simp
  map_mul' σ τ := by
    rw [map_mul, map_mul, map_mul, Units.val_mul, map_mul, map_mul,
      mul_inv, map_mul, map_mul]
    ac_rfl

lemma expected_continuous (p : Primes) (f : NF 0) :
    Continuous fun σ => (ιp p).symm (expected p f σ) := by
  simp only [expected, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, RingEquiv.symm_apply_apply]
  exact ((f.central.lc.comp (ιp p).symm).continuous.comp
      (Ifd.continuous_incl.comp continuous_cycHat.inv)).mul
    ((continuous_algebraMap ..).comp (Units.continuous_val.comp
      ((continuous_unitIn p).comp (continuous_cycQ p))))

lemma expected_local [Kit] (h : q ≠ p) (f : NF 0) {χ} (hc : IsCentral (f.loc q) χ)
    {x g} (hg : IsArt q x g) :
    expected p f (loc q g) = χ x / ν q x := by
  rw [(Classify.central_exists (f.generic q)).unique hc (f.central_loc q)]
  simp only [expected, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [cyc_art_unit hg, Ifd.incl_unit, map_mul, f.central_rat, pow_zero, mul_one, val_unitIn,
    hg.cycQ_ne h, map_zpow₀, map_natCast, map_zpow₀, map_natCast, Ifd.localChar_apply, ν_apply,
    ordq_def, div_eq_mul_inv, inv_zpow, inv_inv]

lemma expected_param [Kit] (h : q ≠ p) (f : NF 0) {α β}
    (hpar : HasParam (f.loc q) α β) {x g} (hg : IsArt q x g) :
    expected p f (loc q g) = α x * β x := by
  rw [expected_local h f (Classify.hasParam_central (f.generic q) hpar) hg,
    SmChar.mul_apply, SmChar.mul_apply, mul_assoc, mul_div_cancel_left₀ _ ((ν q).ne_zero x)]

/-! ## Determinant trick

At almost all Frobenii we have the dichotomy (trace² = 4 det) or (det
is the expected character). Extend by density. Then remove the first
possibility as a requirement, using complex conjugation: if A = ρ(g)
has repeated eigenvalue, writing C = ρ(c), then CA and CA⁻¹ have equal
trace up to a unit. To force a separable spectrum we may need multiplying
by another A. Indeed the trace scales linearly with the exponent once we
divide A by its eigenvalue.
-/

lemma cayley (A : Mat) :
    A * A = A.trace • A - A.det • (1 : Mat) := by
  have h : A ^ 2 - A.trace • A + A.det • (1 : Mat) = 0 := by
    simpa only [Matrix.charpoly_fin_two, map_add, map_sub, map_mul, map_pow,
      Polynomial.aeval_X, Polynomial.aeval_C, Algebra.smul_def, mul_one]
      using Matrix.aeval_self_charpoly A
  rw [sq] at h
  exact sub_eq_zero.mp (by rwa [sub_sub_eq_add_sub, add_sub_right_comm])

lemma tr_step (X A : Mat) :
    (X * A * A).trace = A.trace * (X * A).trace - A.det * X.trace := by
  rw [mul_assoc, cayley, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, trace_sub,
    trace_smul, trace_smul]
  rfl

def Regular (A : GL2) : Prop := A.val.trace^2 ≠ 4 * A.val.det

lemma Regular.of_trace {A : GL2} (h : A.val.trace = 0) : Regular A := by
  unfold Regular
  rw [h, ne_eq, eq_comm, zero_pow (by decide)]
  exact mul_ne_zero (by norm_num) (GeneralLinearGroup.det A).ne_zero

lemma Regular.step {C A : GL2} (hC : C.val.trace = 0) (hA : ¬ Regular A)
    (hCA : ¬ Regular (C*A)) : Regular (C*A*A) ∧ Regular (C*A*A*A) := by
  simp only [Regular, not_not, Units.val_mul, det_mul] at hA hCA ⊢
  rw [tr_step (C.val * A.val), tr_step C.val, hC, mul_zero, sub_zero]
  have ha : A.val.det ≠ 0 := (GeneralLinearGroup.det A).ne_zero
  have hc : C.val.det ≠ 0 := (GeneralLinearGroup.det C).ne_zero
  constructor
  · rw [mul_pow, hA, hCA]
    intro e
    apply mul_ne_zero hc (pow_ne_zero 2 ha)
    linear_combination e/12
  · rw [← mul_assoc A.val.trace, ← sq, hA, ← sub_mul, mul_pow, hCA]
    intro e
    apply mul_ne_zero hc (pow_ne_zero 3 ha)
    linear_combination e/32

lemma extend_det {G : Type*} [Group G] (R : GR G ℂ) (η : G →* ℂ)
    (c) (hc : R.tr c = 0)
    (hr : ∀ g, Regular (R g) → (R.det g).val = η g)
    (g) : (R.det g).val = η g := by
  by_cases hg : Regular (R g)
  · exact hr g hg
  obtain ⟨x,hx,hxg⟩ : ∃ x, Regular (R x) ∧ Regular (R (x*g)) := by
    by_cases hx : Regular (R c * R g)
    · exact ⟨c, .of_trace hc, by rwa [map_mul]⟩
    refine ⟨c*g*g, ?_⟩
    simp only [map_mul]
    exact Regular.step hc hg hx
  have e := hr _ hxg
  rw [map_mul, Units.val_mul, map_mul, ← hr x hx] at e
  exact mul_left_cancel₀ (R.det x).ne_zero e

variable [Kit]

lemma good_ps (f : NF 0) (hg : f.Good q) :
    ∃ α β, IsPS (f.loc q) α β ∧ BothUnram α β :=
  (GLq.Spherical.k_iff (f.generic q)).mp ((f.good_iff q).mp hg)

open Filter

theorem det (f : NF 0) (g) : ((S.rho f).det g).val = expected p f g := by
  let R := S.rho f
  apply extend_det R (expected p f) _ (S.tr_conj f)
  let T := {x | R.tr x ^ 2 = 4 * (R.det x).val} ∪ {x | (R.det x).val = expected p f x}
  have hc : IsClosed T := by
    have htr : Continuous fun x => (ιp p).symm (R.tr x) :=
      (GR.continuous_tr (S.continuous f)).congr fun x => GR.tr_map ..
    have hd : Continuous fun x => (ιp p).symm (R.det x).val :=
      (Units.continuous_val.comp (GR.continuous_det (S.continuous f))).congr
        fun x => congrArg Units.val (GR.det_map ..)
    have h1 := isClosed_eq (htr.pow 2) (continuous_const (y := (ιp p).symm 4) |>.mul hd)
    have h2 := isClosed_eq hd (expected_continuous p f)
    simp only [Pi.pow_apply, Pi.mul_apply, ← map_pow, ← map_mul, RingEquiv.injective _ |>.eq_iff] at h1 h2
    exact h1.union h2
  intro x hx
  suffices x ∈ T from Or.resolve_left this hx
  apply closure_minimal _ hc (dense_FrobQ (fun q => q ≠ p ∧ f.Good q)
    ((show ∀ᶠ q in cofinite, q ≠ p by simp).and f.good_cofinite) x)
  rintro _ ⟨q',y,⟨hne,hg⟩,rfl⟩
  simp only [T, Set.mem_union, Set.mem_ofPred_eq, GR.tr_conj, GR.det_conj]
  have e : expected p f (y * FrobQ q' * y⁻¹) = expected p f (FrobQ q') := by
    rw [map_mul, map_mul, mul_comm _ (expected p f (FrobQ q')), mul_assoc, ← map_mul,
      mul_inv_cancel, map_one, mul_one]
  obtain ⟨α,β,hps,-⟩ := good_ps f hg
  have ha : IsArt q' (primeElt q') (Frob q') := isArt_art _
  rw [e, FrobQ, expected_param hne f (.inl hps) ha]
  exact or_iff_not_imp_left.mpr (Root.det_of_allowed (S.ps_allowed hne hps ha))

variable (h : q ≠ p) (f : NF 0)
include h

theorem det_local {χ} (hc : IsCentral (f.loc q) χ) {x g} (hg : IsArt q x g) :
    (((S.rho f).loc q).det g).val = χ x / ν q x :=
  (S.det f _).trans (expected_local h f hc hg)

theorem det_param {α β} (hp : HasParam (f.loc q) α β) {x g} (hg : IsArt q x g) :
    (((S.rho f).loc q).det g).val = α x * β x :=
  (S.det f _).trans (expected_param h f hp hg)

theorem trace_ps {α β} (hps : IsPS (f.loc q) α β) {x g} (hg : IsArt q x g) :
    ((S.rho f).loc q).tr g = α x + β x :=
  Root.trace_of_allowed (S.ps_allowed h hps hg) (S.det_param h f (.inl hps) hg)

/-- At good primes. -/
theorem good_frob (hg : f.Good q) :
    (S.rho f).tr (FrobQ q) = f.T q ∧
    ((S.rho f).det (FrobQ q)).val = q * f.S q := by
  obtain ⟨α,β,hps,-⟩ := good_ps f hg
  obtain ⟨ht, hs⟩ := f.satake hg (.inl hps)
  have ha : IsArt q (πq q) (Frob q) := prime_eq_pi ▸ isArt_art _
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.ne_zero
  rw [ht, hs, centVal, mul_div_cancel₀ _ hq]
  exact ⟨S.trace_ps h f hps ha, S.det_param h f (.inl hps) ha⟩

omit h [Kit] in
lemma unipotent_one (A : GL2) (ht : A.val.trace = 2) (hd : A.val.det = 1)
    (hf : IsOfFinOrder A) : A = 1 := by
  have h : (A.val - 1) * A.val = A.val - 1 := by
    rw [sub_mul, one_mul, cayley, ht, hd, one_smul, two_smul ℂ, add_sub_right_comm,
      add_sub_cancel_right]
  have hp (m : ℕ) : (A ^ m).val - 1 = (m : ℂ) • (A.val - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Units.val_mul, ← sub_add_cancel (A^m).val 1, ih, add_mul,
        smul_mul_assoc, h, one_mul, add_sub_assoc, Nat.cast_succ, add_smul, one_smul]
  obtain ⟨m,hm,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hz := hp m
  rw [e, Units.val_one, sub_self] at hz
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_left
    (Nat.cast_ne_zero.mpr hm.ne')))

omit h [Kit] in
lemma trivial_label {α} (hu : iner q α = 1) (g) : α (label q g) = 1 := by
  rw [label, ← uq_eq, ← iner_apply, hu]
  rfl

omit h [Kit] in
lemma art_label {g} (hg : g ∈ inertia q) : IsArt q (label q g) g :=
  (isArt_iff_exists _ _).mpr ⟨0, g, hg, by simp, by simp [label]⟩

omit h [Kit] in
lemma finite_subgroup {G : Type*} [Group G] (I : Subgroup G)
    (hi : (I : Set G).Finite) {x} (hx : x ∈ I) : IsOfFinOrder x :=
  have : Finite I := hi.to_subtype
  (Submonoid.isOfFinOrder_coe (H := I.toSubmonoid)).mpr (isOfFinOrder_of_finite (⟨x,hx⟩ : I))

theorem good_unram (hg : f.Good q) : ((S.rho f).loc q).Unram := by
  obtain ⟨α,β,hps,hu⟩ := good_ps f hg
  intro g hI
  have ht := S.trace_ps h f hps (art_label hI)
  have hd := S.det_param h f (.inl hps) (art_label hI)
  rw [trivial_label hu.1, trivial_label hu.2] at ht hd
  let I := (inertia q).map ((S.rho f).loc q)
  exact unipotent_one _ (ht.trans (by norm_num)) (hd.trans (one_mul _))
    (finite_subgroup I (S.ps_finite h hps) ⟨g,hI,rfl⟩)

end OAI.NumberTheory.Transcendence.Modularity.LLC.Spec
