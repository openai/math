module

public import OAI.NumberTheory.Transcendence.Modularity.CM.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Seed.Kernel
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Lift
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The inertially adapted modular seed

The first step in constructing occurrence. We start from a suitably
normalized candidate and either

* at odd p use a neighbor, choosing precision by trace separation, or
* at 2 take an explicit CM seed of `CM.Spec` type. We choose the local
  signs and verify the inertial properties here.

The result is a weight-two newform whose Frobenius data are modeled
by a p-adic representation reducing to the same characteristic
polynomials as our candidate, with prescribed inertia traces:

* same as the candidate at places of nonscalar semisimple inertia;
* ready for transition to possible-Steinberg tests (`SpliceLocal`)
  at places of scalar semisimple inertia.

These are simultaneous conditions at every place away from p.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology
open Nat (Primes)

variable {p q : Primes}

structure Normal (x : GR GQ ℤ_[p]) (a : Primes → ℤ) : Prop extends GR.Candidate x a where
  clear : ∀ q ≠ p, Clear (x.loc q)

structure SpliceLocal (x : GR (GQp q) ℤ_[p]) (s : GR (GQp q) (OBar p)) : Prop where
  regular : ¬Light x → ∀ g ∈ inertia q, s.tr g = (up x).tr g
  light : Light x → ∀ g ∈ inertia q,
    s.tr g = 1 + (s.det g).val ∧
    (s.det g = 1 ∨ p.val = 2 ∧ s.det g = -1)
  unram : p.val = 2 → (red x).Unram → s.Unram

structure Splice (x : GR GQ ℤ_[p]) (s : GR GQ (OBar p)) (f : NF 0) : Prop where
  continuous : Continuous s
  tr : s.reduceBar.tr = x.reduce.toBar.tr
  det : s.reduceBar.det = x.reduce.toBar.det
  almost : ∀ᶠ q in cofinite,
    oToC p (s.tr (FrobQ q)) = f.T q ∧
    oToC p (s.det (FrobQ q)).val = q * f.S q
  at_place : ∀ q ≠ p, SpliceLocal (x.loc q) (s.loc q)

class Splicing : Prop where
  build {p : Primes} {x : GR GQ ℤ_[p]} {a : Primes → ℤ} (hx : Normal x a)
    (h : p.val ≠ 2 → x.HasNeighbors) : ∃ s f, Splice x s f

variable {x : GR GQ ℤ_[p]} {a : Primes → ℤ}

lemma Splice.residual {s : GR GQ (OBar p)} {f : NF 0}
    (h : Splice x s f) (hx : x.reduce.Good) :
    Entry.Residual ⟨0,0,f⟩ x.reduce := by
  filter_upwards [h.almost, eventually_cofinite_ne p] with q hq ne
  simp only [Entry.From, Entry.T, Entry.S, Nat.mul_zero, pow_zero, one_mul]
  constructor
  · rw [← hq.1, Red.oToC_iff, ← GR.tr_map, ← GR.reduceBar, h.tr, Res.toBar, GR.tr_map]
  have hdet : (x.reduce.det (FrobQ q)).val = q.val := by
    simp [hx.det_cyc, cycMod, cycQ_FrobQ ne]
  have hq' : Red p (q * f.S q) q.val := by
    rw [← hq.2, Red.oToC_iff]
    change (Units.map _ _).val = _
    rw [← GR.det_map, ← GR.reduceBar, h.det, Res.toBar, GR.det_map, ← hdet]
    rfl
  have nz : (q.val : ZMod p) ≠ 0 := hdet ▸ Units.ne_zero _
  simpa [mul_div_cancel_left₀, q.2.ne_zero, div_self nz] using hq'.div (Red.natCast ..) nz

lemma base_of_candidate (hx : x.Candidate a) (ne : q ≠ p) :
    Base (x.loc q) where
  ne := ne
  continuous := GR.continuous_loc hx.continuous q
  det g hg := by
    rw [GR.det_loc, hx.det_cyc]
    exact cycQ_inertia _ hg (fun e ↦ ne (Subtype.ext e))

/-! ### Odd p -/

lemma splice_odd (hx : Normal x a) (odd : p.val ≠ 2) (hn : x.HasNeighbors) :
    ∃ s f, Splice x s f := by
  have hf : {q | ¬(x.loc q).Unram}.Finite := hx.unram
  classical
  obtain ⟨n, hn'⟩ := separation p
  obtain ⟨y, b, hy, ⟨f, hf'⟩, e, near⟩ := hn (hf.toFinset.erase p) (by simp) n
  have em : (up y).reduceBar = x.reduce.toBar := by rw [up, GR.reduceBar_zp, e]
  refine ⟨up y, MixedTate.Modular.Weight.two.symm f,
    GR.continuous_map hy.continuous (continuous_algebraMap ..),
    by rw [em], by rw [em], ?_, ?_⟩
  · filter_upwards [hf', hy.tr_frob, eventually_cofinite_ne p] with q hq ht ne
    rw [GR.tr_map, ht, map_intCast, map_intCast, ← hq.1]
    refine ⟨rfl, ?_⟩
    rw [GR.det_map, Units.coe_map, hy.det_cyc, cycQ_FrobQ ne]
    simp [MixedTate.Modular.Weight.Newform.S]
    change _ = q * f.eps q.val
    rw [hq.2, mul_one]
  intro q ne
  have bx := base_of_candidate hx.toCandidate ne
  have by' := base_of_candidate hy ne
  have t (g) (hg : g ∈ inertia q) : (y.loc q).tr g = (x.loc q).tr g := by
    by_cases h : (x.loc q).Unram
    · have hyq : red (y.loc q) g = 1 := by
        change y.reduce (loc q g) = _
        rw [e]
        exact (h.map _ g hg)
      rw [by'.tr_of_red odd hg hyq, GR.tr, h g hg]
      simp
    exact hn' q _ _ by' bx _ hg (near q (by simpa [ne] using h) g)
  rw [GR.loc_map]
  refine ⟨fun _ g hg ↦ by rw [GR.tr_map, GR.tr_map, t g hg], fun hl g hg ↦ ?_,
    fun h ↦ (odd h).elim⟩
  rw [GR.det_map, by'.det g hg, map_one, GR.tr_map, t g hg, hx.clear q ne hl g hg]
  simp [← one_add_one_eq_two]

/-! ### p=2: residual dihedral structure -/

open scoped Matrix
open CM (Imag Adapted)

variable {K : IntermediateField ℚ ℂ}
variable {r : Res p} {c : GK K →* (kBar p)ˣ}

structure Shape (r : Res p) (c : GK K →* (kBar p)ˣ) : Prop where
  two : p.val = 2
  imaginary : Imag K
  continuous : Continuous c
  cubic (g) : c g ^ 3 = 1
  ker (g) : c g = 1 ↔ r g.val = 1
  omits (g : GQ) : r g = 1 → g ∈ GK K

theorem cubic_torus (hp : p.val = 2) :
    ∃ T : Subgroup (GL (Fin 2) (ZMod p)), T.index = 2 ∧ Nat.card T = 3 := by
  have h : Nat.card (GL (Fin 2) (ZMod p)) = 6 := by
    rw [Matrix.card_GL_field, ZMod.card, hp]
    norm_num [Fin.prod_univ_two]
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 3 (h.symm ▸ (by decide : 3 ∣ 6))
  refine ⟨Subgroup.zpowers z, ?_, (Nat.card_zpowers z).trans hz⟩
  have h' := (Subgroup.zpowers z).card_mul_index
  rw [h, Nat.card_zpowers, hz] at h'
  omega

lemma exists_shape (hp : p.val = 2) (hr : r.Good) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧ ∃ (c : GK K →* (kBar p)ˣ), Shape r c := by
  obtain ⟨T, hi, ht⟩ := cubic_torus hp
  obtain ⟨K, hk, he⟩ := exists_GK_eq (T.comap r) ((isOpen_discrete _).preimage hr.continuous)
  have hn : r conjQ ∉ T := by
    intro hc
    have hz : (⟨_, hc⟩ : T) ^ Nat.card T = 1 := pow_card_eq_one'
    rw [ht] at hz
    have h : r conjQ ^ 3 = 1 := congrArg Subtype.val hz
    rw [pow_succ, sq, ← map_mul, conjQ_mul_self, map_one, one_mul] at h
    exact hr.conj_ne_one h
  have im : Imag K := by
    refine ⟨?_, by simpa [he] using hn⟩
    rw [he, Subgroup.index_eq_two_iff]
    refine ⟨conjQ, fun g ↦ ?_⟩
    simp [xor_iff_not_iff, Subgroup.mul_mem_iff_of_index_two hi, hn]
  have : IsCyclic T := isCyclic_of_prime_card ht
  have hmu : Nat.card (rootsOfUnity 3 (kBar p)) = 3 := by
    have : NeZero ((3 : ℕ) : kBar p) := ⟨(CharP.cast_eq_zero_iff (kBar p) p 3).not.mpr
      (by rw [hp]; decide)⟩
    exact card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mpr
      (HasEnoughRootsOfUnity.exists_primitiveRoot _ _)
  let e := mulEquivOfCyclicCardEq (ht.trans hmu.symm)
  let b : GK K →* T := (r.comp (GK K).subtype).codRestrict T
    (fun g ↦ show g.val ∈ T.comap r from he ▸ g.prop)
  let c := (rootsOfUnity ..).subtype.comp (e.toMonoidHom.comp b)
  refine ⟨K, hk, c, hp, im, ?_, fun g ↦ (e (b g)).prop, fun g ↦ ?_,
    fun g hg ↦ by simp [he, hg]⟩
  · have : Continuous b := (hr.continuous.comp continuous_subtype_val).subtype_mk _
    exact (continuous_of_discreteTopology (f := fun z ↦ (e z).val)).comp this
  · change (e (b g)).val = (1 : rootsOfUnity 3 _).val ↔
      (b g).val = (1 : T).val
    rw [Subtype.val_inj, e.map_eq_one_iff, Subtype.val_inj]

lemma tr_of_cube {A : Type*} [CommRing A] [IsDomain A] (m : M₂ A) (hd : Matrix.det m = 1)
    {a : A} (ha : a ^ 2 = 1) (hc : m ^ 3 = a • 1) (hne : m ≠ a • 1) :
    Matrix.trace m = -a := by
  have h1 : m * (Matrix.trace m • 1 - m) = 1 := by
    rw [mul_sub, mul_smul_comm, mul_one, ← sq, char_two, hd, one_smul, sub_sub_cancel]
  have h2 :
      Matrix.trace m • m - (1 : M₂ A) = a • (Matrix.trace m • 1 - m) := by
    calc
      _ = m ^ 2 := by rw [char_two, hd, one_smul]
      _ = m ^ 3 * (Matrix.trace m • 1 - m) := by rw [pow_succ m 2, mul_assoc, h1, mul_one]
      _ = _ := by rw [hc, smul_mul_assoc, one_mul]
  have h : (Matrix.trace m + a) • (m - a • 1) = 0 := by
    rw [smul_sub, smul_smul, add_mul, ← sq, ha, add_smul, add_smul, one_smul]
    rw [smul_sub, smul_smul, mul_comm a, sub_eq_iff_eq_add] at h2
    rw [h2]
    abel
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))

namespace Shape

variable (h : Shape r c) {g : GQ}
include h

lemma binary (z : ZMod p) : z = 0 ∨ z = 1 := by
  have hl := z.val_lt
  have ht := h.two
  simp only [← (ZMod.val_injective p).eq_iff, ZMod.val_zero, ZMod.val_one]
  omega

lemma neg_one : -(1 : ZMod p) = 1 :=
  (h.binary _).resolve_left (neg_ne_zero.mpr one_ne_zero)

lemma det (g : GQ) : (r.det g).val = 1 := (h.binary _).resolve_left (Units.ne_zero _)

lemma cube (hg : g ∈ GK K) : r g ^ 3 = 1 := by
  have := (h.ker ((⟨g,hg⟩ : GK K)^3)).mp (by rw [map_pow, h.cubic])
  rwa [Subgroup.coe_pow, map_pow] at this

lemma commute (hg : g ∈ GK K) {g' : GQ} (hg' : g' ∈ GK K) : Commute (r g) (r g') := by
  let a : GK K := ⟨g,hg⟩
  let b : GK K := ⟨g',hg'⟩
  have := (h.ker (a*b/(b*a))).mp (by simp [mul_comm])
  rwa [Subgroup.coe_div, Subgroup.coe_mul, Subgroup.coe_mul,
    map_div, div_eq_one, map_mul, map_mul] at this

lemma inside_tr (hg : g ∈ GK K) (hne : r g ≠ 1) : r.tr g = -1 :=
  tr_of_cube (r g).val (h.det _) (one_pow _)
    (by rw [← Units.val_pow_eq_pow_val, h.cube hg, Units.val_one, one_smul])
    (by simpa using mt Units.ext hne)

lemma outside_tr (hg : g ∉ GK K) : r.tr g = 0 := by
  rcases h.binary (r.tr g) with ht | ht
  · exact ht
  have hc : (r g).val ^ 2 = - (r g).val - 1 := by
    rw [char_two, ← GR.tr, ht, ← GR.det_apply, h.det, one_smul (ZMod p) (1 : M₂ (ZMod p))]
    nth_rw 1 [← h.neg_one]
    rw [neg_one_smul]
  have em := h.omits (g ^ 3) (by
    rw [map_pow]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, pow_succ, hc, sub_mul, neg_mul, ← sq, hc,
      one_mul, Units.val_one]
    abel)
  rw [pow_succ, (GK K).mul_mem_cancel_left
    (Subgroup.sq_mem_of_index_two h.imaginary.index g)] at em
  exact (hg em).elim

lemma outside_sq (hg : g ∉ GK K) : r (g ^ 2) = 1 := by
  rw [map_pow]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, char_two, ← GR.tr, h.outside_tr hg, ← GR.det_apply,
    h.det, zero_smul, zero_sub, ← neg_smul, h.neg_one, one_smul, Units.val_one]

lemma conjugate (hg : g ∈ GK K) :
    c ⟨_,h.imaginary.both.mpr hg⟩ * c ⟨g,hg⟩ = 1 := by
  rw [← map_mul, h.ker, Subgroup.coe_mul]
  change r (conjQ * g * conjQ * g) = _
  rw [mul_assoc, ← sq, h.outside_sq (by simpa [h.imaginary.left])]

lemma det_induced (g) : (h.imaginary.induced c).det g = r.toBar.det g := by
  have : r.toBar.det g = 1 := by
    rw [Res.toBar, GR.det_map, show r.det g = 1 from Units.ext (h.det _), map_one]
  rw [this]
  by_cases hg : g ∈ GK K
  · rw [h.imaginary.det_induced_mem _ hg, mul_comm, h.conjugate hg]
  rw [h.imaginary.det_induced_notMem _ hg, (h.ker _).mpr (h.outside_sq hg)]
  apply Units.ext
  simpa using congrArg (algebraMap _ (kBar p)) h.neg_one

end Shape

lemma cubic_sum {A : Type*} [CommRing A] [IsDomain A] {z w a : A}
    (ha : a ^ 2 = 1) (hz : z ^ 3 = a) (hw : w * z = 1) (hne : z ≠ a) :
    z + w = -a := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination w * hz - (z^2 - 1) * hw - ha

lemma Shape.tr_induced (h : Shape r c) (g) :
    (h.imaginary.induced c).tr g = r.toBar.tr g := by
  rw [Res.toBar, GR.tr_map]
  by_cases hg : g ∈ GK K
  · rw [h.imaginary.tr_induced_mem _ hg]
    have hc := h.conjugate hg
    by_cases he : r g = 1
    · rw [GR.tr, he, (h.ker ⟨g,hg⟩).mpr he]
      rw [(h.ker ⟨g,hg⟩).mpr he, mul_one] at hc
      simp [hc, one_add_one_eq_two]
      exact (map_ofNat _ _).symm
    rw [h.inside_tr hg he, map_neg, map_one]
    exact cubic_sum (one_pow _)
      (by rw [← Units.val_pow_eq_pow_val, h.cubic, Units.val_one]) (congrArg Units.val hc)
      (fun he' ↦ he ((h.ker ⟨g,hg⟩).mp (Units.ext he')))
  rw [h.imaginary.tr_induced_notMem _ hg, h.outside_tr hg, map_zero]

/-! ### Choosing the signs -/

def H (K : IntermediateField ℚ ℂ) (q : Primes) : Subgroup (GQp q) :=
  inertia q ⊓ (GK K).comap (loc q)

structure Sign (x : GR (GQp q) ℤ_[p]) (ε : H K q →* ℤ_[p]) : Prop where
  continuous : Continuous ε
  square (g) : ε g ^ 2 = 1
  light : Light x → ∀ g, ε g = 1
  cube : ¬Light x → ∀ g : H K q, (x g.val).val ^ 3 = ε g • 1

lemma exists_sign (hs : Shape x.reduce c) (hx : Base (x.loc q)) :
    ∃ ε : H K q →* ℤ_[p], Sign (x.loc q) ε := by
  by_cases hl : Light (x.loc q)
  · exact ⟨1, continuous_const, fun g ↦ one_pow _, fun _ _ ↦ rfl, fun h ↦ (h hl).elim⟩
  let m (g : H K q) := (x.loc q g.val).val
  choose b hsquare hb using show
      ∀ g : H K q, ∃ b : ℤ_[p], b ^ 2 = 1 ∧ m g ^ 3 = b • 1 from by
    intro g
    unfold m
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    exact hx.scalar hl (pow_mem g.prop.1 _) (by rw [map_pow]; exact hs.cube g.prop.2)
  have hc : Continuous m := (Units.continuous_val.comp hx.continuous).comp continuous_subtype_val
  have bc (g) : (m g ^ 3) 0 0 = b g := by simp [hb]
  have mul (g h) : b (g*h) = b g * b h := by
    have co := inertia_commute_red hx.ne hx.continuous g.prop.1 h.prop.1
      (hs.commute g.prop.2 h.prop.2)
    have co' : Commute (m g) (m h) := congrArg Units.val co.eq
    have hm : m (g*h) = m g * m h := by simp [m]
    rw [← bc, hm, co'.mul_pow, hb, hb, smul_mul_assoc, one_mul, smul_smul]
    simp
  have one : b 1 = 1 := by simp [← bc, m]
  exact ⟨⟨⟨b, one⟩, mul⟩, ((hc.pow 3).matrix_elem 0 0).congr bc, hsquare,
    fun h ↦ (hl h).elim, fun _ ↦ hb⟩

variable {ε : H K q →* ℤ_[p]} {R : Finset Primes} {C : GK K →* (OBar p)ˣ}

structure Aligned (x : GR GQ ℤ_[p]) (c : GK K →* (kBar p)ˣ) (R : Finset Primes)
    (C : GK K →* (OBar p)ˣ) (ε : H K q →* ℤ_[p]) : Prop where
  base : Base (x.loc q)
  shape : Shape x.reduce c
  adapted : Adapted c R C
  sign : Sign (x.loc q) ε
  ram : q ∈ R ↔ ¬∀ g, ε g = 1

namespace Aligned

variable (h : Aligned x c R C ε)
include h

lemma match_cube (ι : qbar →+* Qpbar q)
    (e : ∀ g, resQ ι g ∈ GK K ↔ loc q g ∈ GK K) :
    ∀ g : H K q, (C ⟨_,(e _).mpr g.prop.2⟩).val ^ 3 = algebraMap _ _ (ε g) := by
  let f : H K q →* GK K := ((resQ ι).comp (H K q).subtype).codRestrict (GK K)
    (fun g ↦ (e _).mpr g.prop.2)
  have hf : Continuous f := ((continuous_resQ ι).comp continuous_subtype_val).subtype_mk _
  have fm g : f g ∈ inertiaAt K ι :=
    ⟨⟨g.val,(e _).mpr g.prop.2⟩, g.prop.1, rfl⟩
  obtain ⟨sq', nt⟩ := h.adapted.local_rule q h.base.ne ι
  rw [h.ram] at nt
  have nt' : (∀ g, C (f g) ^ 3 = 1) ↔ (∀ g, ε g = 1) := by
    rw [← not_iff_not, ← nt, not_forall]
    refine ⟨fun ⟨g,hg⟩ ↦ ⟨f g, fm g, hg⟩, ?_⟩
    rintro ⟨_, ⟨g,hg,rfl⟩, he⟩
    exact ⟨⟨g.val,hg,(e _).mp g.prop⟩, he⟩
  have ne : q.val ≠ 2 := fun e ↦ h.base.ne (Subtype.ext (e.trans h.shape.two.symm))
  have hc : IsClosed (H K q : Set (GQp q)) :=
    (isClosed_inertia _).inter ((isClosed_GK K).preimage continuous_loc)
  let b := (Units.coeHom _).comp (C.comp f)
  let i := algebraMap ℤ_[p] (OBar p)
  have main : ∀ g, (b ^ 3) g = i (ε g) := by
    apply chi_unique ne hc inf_le_left _ (i.toMonoidHom.comp ε)
    · have hb : Continuous b := Units.continuous_val.comp (h.adapted.continuous.comp hf)
      exact (hb.pow 3).congr (fun g ↦ MonoidHom.pow_apply b 3 g |>.symm)
    · exact (continuous_algebraMap ..).comp h.sign.continuous
    · intro g
      rw [MonoidHom.pow_apply]
      change ((C (f g)).val ^ 3) ^ 2 = _
      rw [← Units.val_pow_eq_pow_val]
      rcases sq' _ (fm g) with e|e <;> simp [e]
    · exact fun g ↦ (map_pow i (ε g) 2).symm.trans (by rw [h.sign.square, map_one])
    · simp only [MonoidHom.pow_apply]
      change (∀ g, (C (f g)).val ^ 3 = 1) ↔ ∀ g, i (ε g) = 1
      simpa [← Units.val_pow_eq_pow_val, map_eq_one_iff i
        (FaithfulSMul.algebraMap_injective _ _)] using nt'
  intro g
  exact (MonoidHom.pow_apply b 3 g).symm.trans (main g)

open IsLocalRing

set_option backward.isDefEq.respectTransparency false in
lemma inside (g : H K q) :
    let a : OBar p := algebraMap _ _ (ε g)
    let z := (C ⟨loc q g.val,g.prop.2⟩).val
    let w := (C ⟨_,h.shape.imaginary.both.mpr g.prop.2⟩).val
    (x.reduce (loc q g.val) = 1 → z = a ∧ w = a) ∧
    (x.reduce (loc q g.val) ≠ 1 → z + w = -a) := by
  intro a z w
  have hz : z ^ 3 = a := h.match_cube (embed q) (fun _ ↦ Iff.rfl) g
  have hw : w ^ 3 = a := by
    let ι := (embed q).comp conjQ.toRingEquiv.toRingHom
    have e y : resQ ι y = conjQ * loc q y * conjQ := by
      rw [resQ_pre, inv_eq_of_mul_eq_one_right conjQ_mul_self]
      rfl
    refine Eq.trans ?_ (h.match_cube ι (fun y ↦ by rw [e, h.shape.imaginary.both]) g)
    exact congrArg (fun s ↦ (C s).val ^ 3) (Subtype.ext (e _).symm)
  have ha : a ^ 2 = 1 := by unfold a; rw [← map_pow, h.sign.square, map_one]
  let π := residue (OBar p)
  have ea : π a = 1 := by
    rcases sq_eq_one_iff.mp ha with e|e
    · rw [e,map_one]
    · rw [e,map_neg,map_one]
      simpa using congrArg (algebraMap _ (kBar p)) h.shape.neg_one
  have ker (s : OBar p) (hc : s ^ 3 = 1) (hπ : π s = 1) : s = 1 := by
    have hn : ¬p.val ∣ 3 := by rw [h.shape.two]; decide
    exact Subtype.ext (eq_of_pow_eq_one (x := s.val) hn
      (congrArg Subtype.val hc) (one_pow _) (residue_eq_iff_norm.mp (hπ.trans (map_one π).symm)))
  have hzπ : π z = 1 ↔ x.reduce (loc q g.val) = 1 := by
    unfold π z
    rw [h.adapted.reduces, Units.val_eq_one, h.shape.ker]
  have hwz : w * z = 1 := by
    refine ker _ (by rw [mul_pow, hz, hw, ← sq, ha]) ?_
    unfold π w z
    rw [map_mul, h.adapted.reduces, h.adapted.reduces, ← Units.val_mul,
      h.shape.conjugate, Units.val_one]
  constructor
  · intro he
    have hza : z * a = 1 :=
      ker _ (by rw [mul_pow, hz, pow_succ, ha, one_mul, ← sq, ha])
        (by rw [map_mul, hzπ.mpr he, ea, one_mul])
    constructor
    · linear_combination a * hza - z * ha
    · linear_combination w * (-hza) + a * hwz
  · intro he
    exact cubic_sum ha hz hwz (fun e ↦ he (hzπ.mp (by rw [e,ea])))

lemma light_inside (hl : Light (x.loc q)) (g : H K q) :
    C ⟨loc q g.val,g.prop.2⟩ = 1 ∧ C ⟨_,h.shape.imaginary.both.mpr g.prop.2⟩ = 1 := by
  have he : x.reduce (loc q g.val) = 1 := by
    by_contra ne
    have hes : (x.reduce.tr (loc q g.val)) ^ 2 = 4 := by
      rw [GR.reduce, GR.tr_map, ← map_pow, ← GR.tr_loc, hl _ g.prop.1, map_ofNat]
    rw [h.shape.inside_tr g.prop.2 ne, neg_one_sq] at hes
    have hv : (4 : ZMod p) = 0 := by
      exact_mod_cast (CharP.cast_eq_zero_iff (ZMod p) p 4).mpr (by rw [h.shape.two]; decide)
    exact one_ne_zero (hes.trans hv)
  obtain ⟨hz,hw⟩ := (h.inside g).1 he
  rw [h.sign.light hl, map_one] at hz hw
  exact ⟨Units.ext hz, Units.ext hw⟩

lemma light_same (hl : Light (x.loc q)) (g : H K q) :
    (h.shape.imaginary.induced C) (loc q g.val) = 1 := by
  apply Units.ext
  rw [h.shape.imaginary.induced_val_mem _ g.prop.2, (h.light_inside hl g).1,
    (h.light_inside hl g).2, Units.val_one, Units.val_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma nonscalar {g : GQ} (hne : x.reduce g ≠ 1) (a : ℤ_[p]) :
    (x g).val ≠ a • 1 := by
  intro em
  let b := PadicInt.toZMod a
  have eb : (x.reduce g).val = b • 1 := by
    rw [GR.reduce, GR.map_apply_val, em]
    ext i j
    simp [Matrix.one_apply, b, apply_ite PadicInt.toZMod]
  rcases h.shape.binary b with e | e
  · have d := h.shape.det g
    simp [GR.det_apply, eb, e] at d
  exact hne (Units.ext (by rw [eb,e,one_smul,Units.val_one]))

lemma regular_outside (hl : ¬Light (x.loc q)) {g : GQp q} (hg : g ∈ inertia q)
    (hn : loc q g ∉ GK K) :
    (x.loc q).tr g = 0 := by
  obtain ⟨a, -, ea⟩ := h.base.scalar hl (pow_mem hg 2) (by
    change x.reduce (loc q (g^2)) = 1
    rw [map_pow, h.shape.outside_sq hn])
  rw [map_pow, Units.val_pow_eq_pow_val, char_two, h.base.det_val hg,
    sub_eq_iff_eq_add, ← add_smul] at ea
  let b := x.loc q g 0 0
  have eb : (x.loc q).tr g * b = a + 1 := by
    simpa [GR.tr, b] using congrArg (fun m ↦ m 0 0) ea
  have hzero : (x.loc q).tr g • ((x.loc q g).val - b • 1) = 0 := by
    rw [smul_sub, smul_smul, eb, GR.tr, ea, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr
    (h.nonscalar (mt (h.shape.omits _) hn) b))

lemma regular_inside (hl : ¬Light (x.loc q)) (g : H K q) :
    (h.shape.imaginary.induced C).tr (loc q g.val) =
      algebraMap _ _ ((x.loc q).tr g.val) := by
  rw [h.shape.imaginary.tr_induced_mem _ g.prop.2]
  by_cases he : x.reduce (loc q g.val) = 1
  · obtain ⟨a, ha, ea⟩ := h.base.scalar hl g.prop.1 he
    have ee := h.sign.cube hl g
    rw [ea, pow_succ, sq, smul_mul_assoc, one_mul, smul_smul, ← sq, ha, one_smul, one_mul] at ee
    obtain ⟨hz,hw⟩ := (h.inside g).1 he
    rw [hz,hw, GR.tr, ea, ee]
    simp [mul_two]
  have ht : (x.loc q).tr g.val = -ε g :=
    tr_of_cube _ (h.base.det_val g.prop.1) (h.sign.square g) (h.sign.cube hl g)
      (h.nonscalar he _)
  rw [ht, map_neg]
  exact (h.inside g).2 he

lemma spliceLocal :
    SpliceLocal (x.loc q) ((h.shape.imaginary.induced C).loc q) where
  regular hl g hg := by
    rw [GR.tr_loc, GR.tr_map]
    by_cases hn : loc q g ∈ GK K
    · exact h.regular_inside hl ⟨g,hg,hn⟩
    rw [h.shape.imaginary.tr_induced_notMem _ hn, h.regular_outside hl hg hn, map_zero]
  light hl g hg := by
    rw [GR.tr_loc, GR.det_loc]
    by_cases hn : loc q g ∈ GK K
    · have e : h.shape.imaginary.induced C (loc q g) = 1 :=
        h.light_same hl ⟨g,hg,hn⟩
      simp [GR.tr, GR.det, e, one_add_one_eq_two]
    rw [h.shape.imaginary.tr_induced_notMem _ hn, h.shape.imaginary.det_induced_notMem _ hn]
    have mem := Subgroup.sq_mem_of_index_two h.shape.imaginary.index (loc q g)
    let s : H K q := ⟨g ^ 2, pow_mem hg _, by change loc q (g ^ 2) ∈ GK K; rwa [map_pow]⟩
    have hc : C ⟨_,mem⟩ = 1 :=
      (congrArg C (Subtype.ext (map_pow (loc q) g 2).symm)).trans (h.light_inside hl s).1
    simp [hc,h.shape.two]
  unram _ hu g hg := by
    have hl : Light (x.loc q) := fun _ hy ↦ h.base.tr_sq_of_red hy (hu _ hy)
    exact h.light_same hl ⟨g,hg,h.shape.omits _ (hu g hg)⟩

end Aligned

theorem splice_two [CM.Seed] (hp : p.val = 2) (hx : x.Candidate a) :
    ∃ s f, Splice x s f := by
  classical
  obtain ⟨K,hK,c,hs⟩ := exists_shape hp hx.good
  choose ε hε using fun q (ne : q ≠ p) ↦ exists_sign hs (base_of_candidate hx ne)
  let S := {q | ∃ h : q ≠ p, ¬∀ g, ε q h g = 1}
  have hf : S.Finite := by
    have hf' : {q | ¬(x.loc q).Unram}.Finite := hx.unram
    apply hf'.subset
    rintro q ⟨ne,hne⟩ hu
    exact hne ((hε q ne).light (light_of_unram hu).1)
  obtain ⟨C,hC,f,hf'⟩ := CM.Seed.exists_lift hp hs.imaginary c hs.continuous hs.cubic hf.toFinset
  have em : (hs.imaginary.induced C).reduceBar = hs.imaginary.induced c := by
    rw [GR.reduceBar, hs.imaginary.map_induced]
    exact congrArg _ (MonoidHom.ext fun g ↦ Units.ext (hC.reduces g))
  refine ⟨hs.imaginary.induced C, f, hs.imaginary.continuous_induced _ hC.continuous,
    by rw [em]; exact funext hs.tr_induced,
    by rw [em]; exact MonoidHom.ext hs.det_induced, hf', fun q ne ↦ ?_⟩
  have h : Aligned x c hf.toFinset C (ε q ne) :=
    ⟨base_of_candidate hx ne, hs, hC, hε q ne, by simp [S, ne]⟩
  exact h.spliceLocal

theorem Splicing.assemblyStep [CM.Seed] : Splicing where
  build {p} {x} {a} hx h := by
    by_cases hp : p.val = 2
    · exact splice_two hp hx.toCandidate
    exact splice_odd hx hp (h hp)

end OAI.NumberTheory.Transcendence.Modularity.Seed
