module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHResidue
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.UniformHSpherical
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.GroupTheory.Archimedean
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Lagrange
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Henselian coordinates: spherical case
-/

@[expose] public section

noncomputable section

/-!
# Choosing a coordinate

Before the orthogonality argument, choose a variable `x` such that over
the corresponding rational function field, there is no value group
extension and residue extension is separable. In the residually
transcendental case lift a separating variable of the residual curve.
In the valuationally transcendental case realize a generator modulo
constant values (cyclicity by the uniform exponent for finite extensions).
The condition also makes sense for immediate valuations (automatic); in
this section we don't yet need spherical completeness.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

open IntermediateField

structure Clean (v : Valuation Ω Γ) (K L : Subfield Ω) : Prop where
  val (f : Ω) (hf : f ∈ L) : Value v K (v f)
  sep (a : k v) (ha : a ∈ res v L) : IsSeparable (res v K) a


private lemma separating_aux {F E : Type} [Field F] [Field E]
    [Algebra F E] [PerfectField F] (x : E)
    (hx : Transcendental F x) [FiniteDimensional F⟮x⟯ E] :
    ∃ y : E, Transcendental F y ∧ Algebra.IsSeparable F⟮y⟯ E := by
  have htx : IsTranscendenceBasis F (fun _ : Unit => x) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
      algebraicIndependent_unique_type_iff, Set.range_const,
      ← isAlgebraic_adjoin_iff_top]
    exact ⟨hx, inferInstance⟩
  have : Algebra.EssFiniteType F F⟮x⟯ := by
    rw [essFiniteType_iff]
    classical
    exact ⟨{x}, by simp⟩
  have := Algebra.EssFiniteType.comp F F⟮x⟯ E
  obtain ⟨s,hs,h⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField F E
  have e : s.card = 1 := by simpa using hs.cardinalMk_eq htx
  obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp e
  rw [Finset.coe_singleton] at h
  exact ⟨y, hs.1.transcendental ⟨y,by simp⟩, h⟩
lemma Curve.separating [IsAlgClosed K] (hL : Curve K L) :
    ∃ y ∈ L, y ∉ K ∧ ∀ f ∈ L, IsSeparable (adj K y) f := by
  obtain ⟨x,hx,hx'⟩ := hL.exists_x
  let E := extFld hL.sub
  have := hL.finite (⟨x,hx⟩:E) hx'
  obtain ⟨y,hy,h⟩ := separating_aux (⟨x,hx⟩:E) (F := K)
    (fun ha => transc hx' (ha.algHom E.val))
  refine ⟨_, y.property, fun he => hy ?_, fun f hf => ?_⟩
  · exact isAlgebraic_algebraMap (x := (⟨_, he⟩:K))
  · let S := K⟮y⟯
    let T := adj K y.val
    let i : S →+* T :=
      (algebraMap S Ω).codRestrict T fun a => by
        have hmap : (S.map E.val).toSubfield = T := by
          unfold S T
          rw [adjoin_map, Set.image_singleton, adj_eq]; rfl
        rw [← hmap]
        exact ⟨_,a.property,rfl⟩
    let := i.toAlgebra
    have : IsScalarTower S T Ω := .of_algebraMap_eq' rfl
    exact ((Algebra.IsSeparable.isSeparable S (⟨f,hf⟩:E)).map
      (IsScalarTower.toAlgHom S E Ω) (IsScalarTower.toAlgHom S E Ω).injective).tower_top T
private def Normalizes (v : Valuation Ω Γ) (K : Subfield Ω) (D : Subfield (k v)) (f : Ω) :=
  ∃ c ∈ K, ∃ g a, f = c * g ∧ Reduces v g a ∧ a ∈ D ∧ a ≠ 0

lemma res_adj [IsAlgClosed K] {x : Ω} {a : k v} (hx : Reduces v x a)
    (ha : a ∉ res v K) :
    (∀ f ∈ adj K x, Value v K (v f)) ∧ res v (adj K x) = adj (res v K) a := by
  let D := adj (res v K) a
  have hm := mem_adj (res v K) a
  have hnorm : ∀ f ∈ adj K x, Normalizes v K D f := by
    apply factor_adj
    · exact fun c hc => ⟨c,hc,1,1,(mul_one _).symm,(place v).one,one_mem _,one_ne_zero⟩
    · intro c hc
      rcases le_or_gt (v c) 1 with h|h
      · obtain ⟨b,hb⟩ := reduces h
        have hm' : b ∈ res v K := ⟨_,hc,hb⟩
        exact ⟨1,one_mem _,_,_, (one_mul _).symm,hx.sub hb, sub_mem hm (le_adj hm'),
          sub_ne_zero.mpr (fun e => ha (e.symm ▸ hm'))⟩
      · have hc' := (map_ne_zero v).mp (ne_zero_of_lt h)
        have hred : Reduces v (x / c) 0 :=
          reduces_zero.mpr (by rw [v.map_div, div_lt_iff₀ (zero_lt_one.trans h), one_mul]; exact hx.le.trans_lt h)
        refine ⟨_, hc, _, _, ?_, hred.sub (place v).one, sub_mem (zero_mem _) (one_mem _), by simp⟩
        rw [mul_sub, mul_div_cancel₀ _ hc', mul_one]
    · rintro _ _ ⟨_,hc,_,_,rfl,hg,hb,h⟩ ⟨_,hc',_,_,rfl,hg',hb',h'⟩
      exact ⟨_,mul_mem hc hc',_,_,mul_mul_mul_comm ..,hg.mul hg',mul_mem hb hb',mul_ne_zero h h'⟩
    · rintro _ ⟨_,hc,_,_,rfl,hg,hb,h⟩
      exact ⟨_,inv_mem hc,_,_,mul_inv _ _,hg.inv h,inv_mem hb, inv_ne_zero h⟩
  constructor
  · intro f hf
    obtain ⟨c,hc,_,_,rfl,hg,_,h⟩ := hnorm f hf
    rw [map_mul, (reduces_ne hg).mp h, mul_one]
    exact Value.of_mem hc
  · refine le_antisymm ?_ (adj_le (res_mono _ le_adj) ⟨_,mem_adj _ _,hx⟩)
    rintro t ⟨f,hf,ht⟩
    obtain ⟨c,hc,g,b,rfl,hg,hb,h⟩ := hnorm f hf
    have he := Reduces.le ht
    rw [map_mul, (reduces_ne hg).mp h, mul_one] at he
    obtain ⟨d,hd⟩ := reduces he
    rw [ht.unique (hd.mul hg)]
    exact mul_mem (le_adj ⟨_,hc,hd⟩) hb
private lemma coord_res [IsAlgClosed K] (h : Curve K L)
    (hbig : ¬ res v L ≤ res v K) :
    ∃ x ∈ L, x ∉ K ∧ Clean v (adj K x) L := by
  have sep : Curve (res v K) (res v L) := by
    refine ⟨res_mono v h.sub, ?_, ?_⟩
    · exact Set.not_subset.mp hbig
    intro a ha ha'
    obtain ⟨x,hx,r⟩ := ha
    have := h.fd x hx fun e => ha' ⟨_,e,r⟩
    have hi := adj_le h.sub hx
    have H : ∀ D, D = res v (adj K x) →
        ∀ hD : D ≤ res v L, FiniteDimensional D (extFld hD) := by
      rintro _ rfl _
      exact finite_res hi
    exact H _ (res_adj r ha').2.symm _
  obtain ⟨a,⟨x,hx,r⟩,ha,hsep⟩ := sep.separating
  have hx' : x ∉ K := fun e => ha ⟨_,e,r⟩
  obtain ⟨hv,hr⟩ := res_adj r ha
  refine ⟨x,hx,hx',?_,by rw [hr]; exact hsep⟩
  intro f hf
  obtain ⟨n,hn,m⟩ := h.value v hx hx'
  obtain ⟨g,hg,e⟩ := m f hf
  exact (Value.root (e ▸ hv g hg) hn).mono le_adj
private lemma cyclic_adj [IsAlgClosed K] {x : Ω} (h : ¬ Value v K (v x)) :
    ∀ g ∈ adj K x, ∃ m : ℤ, Value v K (v g / v x ^ m) := by
  have hx : v x ≠ 0 := fun e => h (e.symm ▸ Value.zero)
  apply factor_adj
  · exact fun c hc => ⟨0, by simpa using (Value.of_mem (v := v) hc)⟩
  · intro c hc
    have ne : v x ≠ v (-c) := fun e =>
      h ⟨_, neg_mem hc, e.symm⟩
    rw [sub_eq_add_neg, v.map_add_of_distinct_val ne, v.map_neg]
    rcases le_total (v x) (v c) with h|h
    · exact ⟨0, by simpa [max_eq_right h] using (Value.of_mem (v := v) hc)⟩
    · exact ⟨1, by rw [max_eq_left h,zpow_one,div_self hx]; exact Value.one⟩
  · rintro f g ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n, by rw [map_mul, zpow_add₀ hx, ← div_mul_div_comm]; exact hm.mul hn⟩
  · rintro f ⟨m,hm⟩
    exact ⟨-m, by rw [v.map_inv,zpow_neg, inv_div_inv, ← inv_div]; exact hm.inv⟩

private lemma coord_val [IsAlgClosed K] [IsAlgClosed Ω] (h : Curve K L) :
    ∃ x ∈ L, x ∉ K ∧ ∀ f ∈ L, Value v (adj K x) (v f) := by
  by_cases small : ∀ f ∈ L, Value v K (v f)
  · obtain ⟨x,hx,hx'⟩ := h.exists_x
    exact ⟨x,hx,hx', fun f hf => (small f hf).mono le_adj⟩
  push Not at small
  obtain ⟨z,hz,bad⟩ := small
  obtain ⟨n,hn,e⟩ := h.value v hz fun hx => bad (Value.of_mem hx)
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  have ht : v t ≠ 0 := by
    intro h0
    apply bad
    rw [map_pow,h0]
    exact Value.zero.pow n
  let H : AddSubgroup ℤ :=
    { carrier := {m | Value v L (v t ^ m)}
      zero_mem' := show Value .. from zpow_zero (v t) ▸ Value.one
      add_mem' := fun {m k} hm hk => show Value .. from zpow_add₀ ht m k ▸ Value.mul hm hk
      neg_mem' := fun {m} hm => show Value .. from zpow_neg (v t) m ▸ Value.inv hm }
  obtain ⟨b,hb⟩ := Int.subgroup_cyclic H
  obtain ⟨x,hx,hv⟩ : Value v L (v t ^ b) :=
    show b ∈ H from hb ▸ AddSubgroup.subset_closure rfl
  suffices val : ∀ f ∈ L, Value v (adj K x) (v f) from
    ⟨x,hx,fun h' => bad ((val _ hz).mono (adj_le le_rfl h')), val⟩
  intro f hf
  by_cases h0 : v f = 0
  · rw [h0]; exact Value.zero
  obtain ⟨g,hg,eg⟩ := e f hf
  obtain ⟨m,hm⟩ := cyclic_adj bad g hg
  have hc : Value v K (v f / v t ^ m) := by
    apply Value.root _ hn
    rw [div_pow, ← eg, ← zpow_natCast, ← zpow_mul,
      mul_comm, zpow_mul, zpow_natCast, ← map_pow]
    exact hm
  have mem : m ∈ H := by
    have := (Value.of_mem hf).div (hc.mono h.sub)
    rwa [div_div_cancel₀ h0] at this
  have mem' : Value v (adj K x) (v t ^ m) := by
    rw [hb, AddSubgroup.mem_closure_singleton] at mem
    obtain ⟨a, rfl⟩ := mem
    rw [smul_eq_mul, mul_comm, zpow_mul, ← hv]
    exact (Value.of_mem (mem_adj K x)).zpow a
  simpa only [div_mul_cancel₀ _ (zpow_ne_zero m ht)] using (hc.mono le_adj).mul mem'

lemma Curve.coordinate [IsAlgClosed K] [IsAlgClosed Ω] (h : Curve K L)
    (v : Valuation Ω Γ) :
    ∃ x ∈ L, x ∉ K ∧ Clean v (adj K x) L := by
  by_cases small : res v L ≤ res v K
  · obtain ⟨x,hx,hx',val⟩ := coord_val (v := v) h
    refine ⟨x,hx,hx',val,fun a ha => ?_⟩
    exact isSeparable_algebraMap (x := (⟨a,res_mono _ le_adj (small ha)⟩:res v (adj K x)))
  · exact coord_res h small

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

/-!
# Integral polynomials and certificates

For construction it will be convenient to work with an ambient-polynomial
version of certificates, ignoring irreducibility (it can be restored
throughout by taking the minimal polynomial).
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

def ints (v : Valuation Ω Γ) : Subring Ω[X] :=
  (lifts (algebraMap (O v) Ω)).toSubring ⟨-1, by simp⟩

def Over (K : Subfield Ω) (p : Ω[X]) : Prop := ∀ n, p.coeff n ∈ K

def Written (v : Valuation Ω Γ) (K : Subfield Ω) (t f : Ω) : Prop :=
  ∃ a ∈ K, ∃ g ∈ ints v, ∃ h ∈ ints v,
    Over K g ∧ Over K h ∧
    v (g.eval t) = 1 ∧ v (h.eval t) = 1 ∧ f = a * (g.eval t / h.eval t)

def RawCert (v : Valuation Ω Γ) (K : Subfield Ω) (s : Set Ω) (t : Ω) : Prop :=
  v t ≤ 1 ∧ (∃ p ∈ ints v, Over K p ∧ p.Monic ∧
    p.eval t = 0 ∧ v (p.derivative.eval t) = 1) ∧
    ∀ f ∈ s, Written v K t f

variable {p q : Ω[X]} {x y : Ω}

lemma mem_ints : p ∈ ints v ↔ ∀ n, v (p.coeff n) ≤ 1 := by
  rw [show p ∈ ints v ↔ _ from (lifts_iff_coeff_lifts p (f := algebraMap (O v) Ω))]
  exact forall_congr' fun n =>
    ⟨by rintro ⟨a,h⟩; exact h ▸ a.property, fun h => ⟨⟨_,h⟩,rfl⟩⟩

lemma X_ints : X ∈ ints v := ⟨X,map_X _⟩

lemma C_ints (hx : v x ≤ 1) : C x ∈ ints v :=
  ⟨C (⟨x,hx⟩:O v),map_C ..⟩

lemma mapped_ints (P : K[X]) :
    P.map K.subtype ∈ ints v ↔ IntegralCoeffs v P := by
  simp [mem_ints, IntegralCoeffs]

lemma deri_ints (hp : p ∈ ints v) : p.derivative ∈ ints v := by
  obtain ⟨p,rfl⟩ := hp
  exact ⟨_, (derivative_map ..).symm⟩

lemma eval_ints (hp : p ∈ ints v) (hx : v x ≤ 1) : v (p.eval x) ≤ 1 := by
  obtain ⟨q,rfl⟩ := hp
  rw [coe_mapRingHom]
  rw [show x = algebraMap (O v) Ω ⟨x,hx⟩ from rfl, eval_map_apply]
  exact (q.eval ⟨x,hx⟩).property
lemma taylor_ints (hp : p ∈ ints v) (hx : v x ≤ 1) (hy : v y ≤ 1) :
    ∃ c, v c ≤ 1 ∧ c * y ^ 2 + p.derivative.eval x * y + p.eval x = p.eval (x + y) := by
  obtain ⟨q,rfl⟩ := hp
  obtain ⟨c,hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add q ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨_, c.property, ?_⟩
  have h := congrArg (algebraMap (O v) Ω) hc
  rw [map_add, map_add, map_mul, map_pow, map_mul, ← eval_map_apply, ← eval_map_apply,
    ← eval_map_apply, ← derivative_map, map_add] at h
  exact h

lemma diff_norm (hp : p ∈ ints v) (hx : v x ≤ 1) (hy : v (y-x) < 1)
    (hd : v (p.derivative.eval x) = 1) :
    v (p.eval y - p.eval x) = v (y-x) := by
  obtain ⟨c,hc,h⟩ := taylor_ints hp hx hy.le
  rw [add_sub_cancel, sq, ← mul_assoc, ← add_mul] at h
  have he : v (c * (y-x)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hc).trans_lt hy
  rw [← h, add_sub_cancel_right, map_mul,
    v.map_add_of_distinct_val ((he.trans_eq hd.symm).ne), hd, max_eq_right he.le, one_mul]

lemma divisor_ints (hp : p ∈ ints v) (hm : p.Monic) (hq : q.Monic) (hd : q ∣ p) :
    q ∈ ints v := by
  obtain ⟨r,rfl,-,hr⟩ :=
    lifts_and_degree_eq_and_monic (f := algebraMap (O v) Ω) hp hm
  obtain ⟨s,hs⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd Ω hr hd
  rw [hq.leadingCoeff, map_one, mul_one] at hs
  exact ⟨s,hs⟩

lemma over_iff : Over K p ↔ p ∈ lifts K.subtype := by
  rw [lifts_iff_coeff_lifts]
  exact forall_congr' fun n => Subtype.range_val ▸ Iff.rfl

lemma eval_subtype (p : K[X]) (t : Ω) : (p.map K.subtype).eval t = aeval t p := by
  rw [eval_map, aeval_def, show algebraMap K Ω = K.subtype from rfl]

lemma Over.alg (hp : Over K p) (hm : p ≠ 0) (he : p.eval x = 0) :
    IsAlgebraic K x := by
  obtain ⟨P,rfl⟩ := over_iff.mp hp
  exact ⟨P, mt (fun e => by rw [e,map_zero]) hm, (eval_subtype P x).symm.trans he⟩

lemma RawCert.alg {s : Set Ω} (h : RawCert v K s x) : IsAlgebraic K x := by
  obtain ⟨p,_,hp,hm,he,_⟩ := h.2.1
  exact hp.alg hm.ne_zero he

lemma RawCert.certified {s : Set Ω} (h : RawCert v K s x) :
    Certified v K s x := by
  have hi := h.alg.isIntegral
  obtain ⟨hx, ⟨p,hp,ov,hm,he,hd⟩, write⟩ := h
  let q := (minpoly K x).map K.subtype
  have eq : q.eval x = 0 := (eval_subtype ..).trans (minpoly.aeval _ _)
  have hq : q.Monic := (minpoly.monic hi).map _
  have dvd : q ∣ p := by
    obtain ⟨P,rfl⟩ := over_iff.mp ov
    exact map_dvd (mapRingHom K.subtype)
      (minpoly.dvd K x ((eval_subtype P x).symm.trans he))
  have iq := divisor_ints hp hm hq dvd
  refine ⟨_, minpoly.monic hi, minpoly.irreducible hi, (mapped_ints _).mp iq, hx,
    minpoly.aeval _ _, ?_, ?_⟩
  · rw [← eval_subtype, ← derivative_map]
    apply le_antisymm (eval_ints (deri_ints iq) hx)
    obtain ⟨r,rfl⟩ := dvd
    have mr : r.Monic := by
      have e := hm.leadingCoeff
      rwa [leadingCoeff_mul, hq.leadingCoeff, one_mul] at e
    rw [derivative_mul, eval_add, eval_mul, eval_mul, eq, zero_mul, add_zero, map_mul] at hd
    rw [← hd]
    exact mul_le_of_le_one_right' (eval_ints (divisor_ints hp hm mr (dvd_mul_left ..)) hx)
  intro f hf
  obtain ⟨a,ha,g,hg,r,hr,og,or',gv,rv,e⟩ := write f hf
  obtain ⟨G,rfl⟩ := over_iff.mp og
  obtain ⟨R,rfl⟩ := over_iff.mp or'
  refine ⟨⟨a,ha⟩,G,R,(mapped_ints _).mp hg,(mapped_ints _).mp hr,?_⟩
  rw [← eval_subtype, ← eval_subtype]
  exact ⟨gv,rv,e⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

/-!
# Separating by the residue of an element

Given a coordinate with unchanged values and separable residue,
consider a nonidentity conjugation over its field. It cannot act trivially
on leading terms: else its relative displacement attains its maximum
(on the finite frame!), and living over a residue-separable extension
this is impossible by a derivative argument.

By avoidance with the infinite residue field, we extract a single
integral (in the sense of bounded on all conjugates) separator, moved by
an amount of norm one by each nonidentity conjugation.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

namespace Sep

variable {K₀ : Subfield Ω} {E : IntermediateField K Ω}

private def Small (v : Valuation Ω Γ) (σ : E →ₐ[K] Ω) :=
  ∀ x : E, (x:Ω) ≠ 0 → v (σ x - x) < v x

private lemma isom {σ : E →ₐ[K] Ω} (h : Small v σ) (x : E) :
    v (σ x) = v x := by
  by_cases hx : x = 0
  · simp [hx]
  have he := h x (by simpa)
  simpa [max_eq_right he.le] using v.map_add_of_distinct_val he.ne

private def rate (v : Valuation Ω Γ) (σ : E →ₐ[K] Ω) (x : E) : Γ :=
  v (σ x - x) / v x

private lemma rate_le {σ : E →ₐ[K] Ω} (x : E) (r : Γ) :
    rate v σ x ≤ r ↔ v (σ x - x) ≤ r * v x := by
  by_cases hx : x = 0
  · simp [hx, rate]
  exact div_le_iff₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr (by simpa)))

private lemma max_rate (sub : K₀ ≤ K) (F : Frame v K₀ E)
    (σ : E →ₐ[K] Ω) (h : Small v σ) :
    ∃ y : E, ∀ x : E, rate v σ x ≤ rate v σ y := by
  let s := insert 0 (Subtype.val ⁻¹' F.elt : Set E)
  have hs : s.Finite := (F.finite.preimage Subtype.val_injective.injOn).insert 0
  obtain ⟨y,_,hy⟩ := s.exists_max_image (rate v σ) hs (Set.insert_nonempty ..)
  let r := rate v σ y
  let P (x : Ω) := ∃ a : E, (a:Ω) = x ∧ v (σ a - x) ≤ r * v x
  suffices step : ClosedOps v K₀ P by
    refine ⟨y, fun x => (rate_le ..).mpr ?_⟩
    have he a (ha : a ∈ F.elt) : P a :=
      ⟨⟨_,F.sub ha⟩,rfl,(rate_le ..).mp (hy _ (Or.inr ha))⟩
    obtain ⟨a,e,hz⟩ := F.lift P step he _ x.property
    rwa [show a = x from Subtype.ext e] at hz
  constructor
  · intro a ha
    refine ⟨algebraMap K E ⟨a,sub ha⟩,rfl,?_⟩
    rw [σ.commutes, show algebraMap K Ω ⟨a,sub ha⟩ = a from rfl, sub_self, map_zero]
    exact zero_le
  · rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩
    refine ⟨a*b,rfl,?_⟩
    rw [map_mul, map_mul,
      show σ a * σ b - a * b = (σ a - a) * σ b + (σ b - b) * a by ring]
    apply (v.map_add ..).trans
    rw [map_mul, isom h, map_mul, ← mul_assoc]
    exact max_le (mul_le_mul_left ha _) ((mul_le_mul_left hb _).trans (mul_right_comm ..).le)
  · rintro _ ⟨a,rfl,ha⟩
    refine ⟨a⁻¹,rfl,?_⟩
    by_cases hz : a = 0
    · simp [hz]
    rw [map_inv₀, inv_sub_inv (by simpa) (by simpa), v.map_div, map_mul,
      isom h, v.map_inv]
    have hp := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr (show (a:Ω) ≠ 0 by simpa))
    rwa [div_le_iff₀ (mul_pos hp hp), mul_assoc, inv_mul_cancel_left₀ hp.ne', v.map_sub_swap]
  · rintro _ _ ⟨a,rfl,ha⟩ ⟨b,rfl,hb⟩ he
    refine ⟨a+b,rfl,?_⟩
    rw [map_add, add_sub_add_comm, he]
    exact (v.map_add ..).trans (max_le
      (ha.trans (mul_le_mul_right (le_max_left ..) _))
      (hb.trans (mul_le_mul_right (le_max_right ..) _)))

lemma unit_factor (c : Clean v K E.toSubfield) (x : E) :
    ∃ (a : K) (z : E), v z = 1 ∧ x = algebraMap K E a * z := by
  by_cases hx : x = 0
  · exact ⟨0,1,by simp,by simp [hx]⟩
  obtain ⟨a,ha,e⟩ := c.val x x.property
  have hp : v a ≠ 0 := by simpa [e]
  let y := algebraMap K E ⟨a,ha⟩
  have hy : (y:Ω) = a := rfl
  have hz : y ≠ 0 := by simpa [←hy] using hp
  refine ⟨⟨a,ha⟩,x/y,?_,(mul_div_cancel₀ x hz).symm⟩
  rw [E.coe_div, hy, v.map_div, ← e, div_self hp]

private lemma diff_factor (σ : E →ₐ[K] Ω) (a : K) (z : E) :
    v (σ (algebraMap K E a * z) - (algebraMap K E a * z : E)) =
      v a * v (σ z - z) := by
  rw [map_mul, σ.commutes, ← map_mul, mul_sub]
  rfl

private lemma unit_moved (sub : K₀ ≤ K) (F : Frame v K₀ E)
    (c : Clean v K E.toSubfield)
    (σ : E →ₐ[K] Ω) (ne : σ ≠ E.val) :
    ∃ z : E, v z = 1 ∧ 1 ≤ v (σ z - z) := by
  by_contra! none
  have norm (a : K) {z : E} (hz : v z = 1) :
      v (algebraMap K E a * z : E) = v a := by rw [E.coe_mul,map_mul,hz,mul_one]; rfl
  have small : Small v σ := by
    intro x
    obtain ⟨a,z,hz,rfl⟩ := unit_factor c x
    intro hx
    have hp := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hx)
    rw [norm a hz] at hp
    rw [diff_factor, norm a hz]
    exact mul_lt_of_lt_one_right hp (none z hz)
  obtain ⟨y,hy⟩ := max_rate sub F σ small
  obtain ⟨a,z,hz,rfl⟩ := unit_factor c y
  let r := v (σ z - z)
  have he (x : E) : v (σ x - x) ≤ r * v x := by
    rw [← rate_le]
    apply (hy x).trans
    rw [rate_le, diff_factor, norm a hz, mul_comm]
  have hp : 0 < r := by
    by_contra! e
    refine ne (AlgHom.ext fun x => ?_)
    specialize he x
    simpa [le_antisymm e zero_le, sub_eq_zero] using he
  obtain ⟨b,hb⟩ := reduces hz.le
  obtain ⟨p,hp',hp0,hd⟩ := exists_simple hb (c.sep b ⟨_,z.property,hb⟩)
  have hdiff := diff_norm ((mapped_ints p).mpr hp') hz.le (none z hz)
    (by rw [derivative_map, eval_subtype]; exact hd)
  have hev : aeval (z:Ω) p = (aeval z p:E) := aeval_algHom_apply E.val z p
  rw [eval_subtype, eval_subtype, aeval_algHom_apply, hev] at hdiff
  rw [hev] at hp0
  exact ((he _).trans_lt (mul_lt_of_lt_one_right hp hp0)).ne hdiff

section

open Filter

variable [Infinite (res v K)]

private lemma avoid (S : Set Ω) (hS : S.Finite) :
    ∃ a : K, v a = 1 ∧ ∀ x ∈ S, v (x+a) = max (v x) 1 := by
  choose f hf hr using fun a : res v K => mem_res.mp a.property
  have e (x : Ω) : ∀ᶠ a in cofinite, 1 ≤ v (x + f a) := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    have h (a : res v K) (ha : ¬ 1 ≤ v (x + f a)) : Reduces v (-x) (a:k v) := by
      have := (hr a).sub (reduces_zero.mpr (lt_of_not_ge ha))
      simpa using this
    exact Subtype.ext ((h a ha).unique (h b hb))
  obtain ⟨a,ha,h⟩ := ((eventually_cofinite_ne (0 : res v K)).and
    ((eventually_all_finite hS).mpr (fun x _ => e x))).exists
  have he := (reduces_ne (hr a)).mp (by simpa)
  refine ⟨⟨_,hf a⟩, he, fun x hx => ?_⟩
  change v (x + f a) = _
  by_cases g : v x = v (f a)
  · apply le_antisymm (he ▸ v.map_add ..)
    rw [g, he, max_self]
    exact h x hx
  rw [v.map_add_of_distinct_val g, he]

def Bdd (v : Valuation Ω Γ) (y : E) : Prop :=
  ∀ σ : E →ₐ[K] Ω, v (σ y) ≤ 1

def Dist (v : Valuation Ω Γ) (σ : E →ₐ[K] Ω) (x : E) : Γ :=
  v (σ x - x)

omit [Infinite (res v K)] in
lemma dist_le {y : E} (h : Bdd v y) (σ : E →ₐ[K] Ω) : Dist v σ y ≤ 1 :=
  (v.map_sub ..).trans (max_le (h σ) (h E.val))

variable [FiniteDimensional K E]

lemma clip (x : E) (hx : v x = 1) :
    ∃ g : E, Bdd v g ∧ Bdd v (x*g) ∧ v g = 1 ∧
      ∀ σ : E →ₐ[K] Ω, 1 ≤ Dist v σ x → Dist v σ g = 1 := by
  obtain ⟨a,_,h⟩ := avoid (v := v) (K := K) _
    (Set.finite_range fun σ : E →ₐ[K] Ω => σ x)
  let y := x + algebraMap K E a
  have hy (σ : E →ₐ[K] Ω) : v (σ y) = max (v (σ x)) 1 := by
    rw [map_add, σ.commutes]
    exact h _ (Set.mem_range_self σ)
  have he : v y = 1 := by simpa [hx] using hy E.val
  have hb : Bdd v y⁻¹ := by
    intro σ
    rw [map_inv₀, v.map_inv, hy]
    exact inv_le_one_of_one_le₀ (le_max_right ..)
  have hp (σ : E →ₐ[K] Ω) : 0 < max (v (σ x)) 1 :=
    zero_lt_one.trans_le (le_max_right ..)
  refine ⟨y⁻¹,hb,fun σ => ?_,by rw [E.coe_inv,v.map_inv,he,inv_one],fun σ hd => ?_⟩
  · rw [map_mul,map_inv₀,map_mul,v.map_inv,hy,← div_eq_mul_inv,
      div_le_iff₀ (hp σ),one_mul]
    exact le_max_left ..
  apply le_antisymm (dist_le hb σ)
  have hn : (y : Ω) ≠ 0 := (map_ne_zero v).mp (he.trans_ne one_ne_zero)
  have he' : σ y - y = σ x - x := by
    rw [map_add, σ.commutes, E.coe_add]
    exact add_sub_add_right_eq_sub ..
  rw [Dist, map_inv₀, E.coe_inv, inv_sub_inv (by simpa using hn) hn,
    v.map_div,v.map_sub_swap,he',map_mul,he,mul_one,hy,le_div_iff₀ (hp σ),one_mul]
  refine max_le ?_ hd
  simpa using (v.map_add (σ x - x) x).trans (max_le le_rfl (hx.trans_le hd))

private lemma combine {x y : E} (hx : Bdd v x) (hy : Bdd v y) :
    ∃ z : E, Bdd v z ∧ ∀ σ, max (Dist v σ x) (Dist v σ y) ≤ Dist v σ z := by
  let r (σ : E →ₐ[K] Ω) := (σ x - x) / (σ y - y)
  obtain ⟨a,ha,h⟩ := avoid (v := v) (K := K) _ (Set.finite_range r)
  refine ⟨x + algebraMap K E a * y, fun σ => ?_, fun σ => ?_⟩
  · rw [map_add,map_mul,σ.commutes]
    apply (v.map_add ..).trans
    rw [map_mul, show algebraMap K Ω a = (a:Ω) from rfl, ha, one_mul]
    exact max_le (hx σ) (hy σ)
  unfold Dist
  rw [map_add,map_mul,σ.commutes,E.coe_add,E.coe_mul,
    show (algebraMap K E a : Ω) = algebraMap K Ω a from rfl, add_sub_add_comm, ← mul_sub]
  by_cases hz : σ y - y = 0
  · simp [hz]
  have he := h _ (Set.mem_range_self σ)
  rw [show σ x - x = r σ * (σ y - y) from (div_mul_cancel₀ _ hz).symm, ← add_mul, map_mul,
    map_mul, show algebraMap K Ω a = (a:Ω) from rfl, he]
  exact max_le (mul_le_mul_left (le_max_left ..) _)
    (le_mul_of_one_le_left' (le_max_right ..))
lemma separate (sub : K₀ ≤ K) (F : Frame v K₀ E)
    (c : Clean v K E.toSubfield) :
    ∃ y : E, Bdd v y ∧ ∀ σ : E →ₐ[K] Ω, σ ≠ E.val → Dist v σ y = 1 := by
  let S := {σ : E →ₐ[K] Ω | σ ≠ E.val}
  suffices ∀ T : Set (E →ₐ[K] Ω), T.Finite → T ⊆ S →
      ∃ y : E, Bdd v y ∧ ∀ σ ∈ T, Dist v σ y = 1 from
    this S (Set.toFinite _) le_rfl
  intro T ht
  induction T, ht using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0, fun _ => by simp, by simp⟩
  | @insert σ T _ _ ih =>
    rw [Set.insert_subset_iff]
    rintro ⟨hσ,ht⟩
    obtain ⟨y,hy,hy'⟩ := ih ht
    obtain ⟨z,hz,hz'⟩ := unit_moved sub F c σ hσ
    obtain ⟨g,hg,_,_,he⟩ := clip z hz
    obtain ⟨x,hx,hx'⟩ := combine hy hg
    refine ⟨x,hx,fun τ hτ => le_antisymm (dist_le hx τ) (le_trans ?_ (hx' τ))⟩
    rcases hτ with h|h
    · rw [h, he σ hz']
      exact le_max_right ..
    · rw [hy' τ h]
      exact le_max_left ..

end

end Sep

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

/-!
# Extraction by Lagrange interpolation

From a bounded separator, we have the nodal polynomial of all its
conjugates, with unit derivative. Any bounded element times this derivative
is also given by an integral polynomial (over the same base), using all
the one-factor-deletion polynomials.

Concludes the spherical case.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Polynomial

variable {Ω Γ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation Ω Γ} {K L : Subfield Ω}

open Lagrange _root_.OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H.Sep


private lemma over_fixed [IsAlgClosed Ω] [CharZero Ω] (p : Ω[X])
    (h : ∀ σ : Ω ≃ₐ[K] Ω, mapRingHom σ.toRingEquiv.toRingHom p = p) : Over K p := by
  intro n
  have h' (σ : Ω ≃ₐ[K] Ω) : σ (p.coeff n) = p.coeff n :=
    (coeff_map σ.toRingEquiv.toRingHom n).symm.trans (congrArg (·.coeff n) (h σ))
  obtain ⟨a,e⟩ := (Fields.fixed_iff K _).mp h'
  exact e ▸ a.property

section

variable {E : IntermediateField K Ω} {y : E}

private lemma poly_int (h : Bdd v y)
    (s : Finset (E →ₐ[K] Ω)) :
    nodal s (fun σ => σ y) ∈ ints v :=
  (ints v).prod_mem (fun σ _ => sub_mem X_ints (C_ints (h σ)))

private lemma poly_aut (y : E) (τ : Ω ≃ₐ[K] Ω)
    (s t : Finset (E →ₐ[K] Ω))
    (h : ∀ σ, σ ∈ s ↔ (AlgEquiv.arrowCongr (AlgEquiv.refl) τ σ) ∈ t) :
    mapRingHom τ.toRingEquiv.toRingHom (nodal s (fun σ => σ y)) =
      nodal t (fun σ => σ y) := by
  rw [nodal, map_prod]
  refine Finset.prod_equiv _ h fun σ _ => ?_
  rw [map_sub, coe_mapRingHom, map_X, map_C]
  rfl

variable [IsAlgClosed Ω] [CharZero Ω] [Fintype (E →ₐ[K] Ω)]

private lemma q_poly (h : Bdd v y) (f : E) (hf : Bdd v f) :
    ∃ q ∈ ints v, Over K q ∧ q.eval (y:Ω) =
      f * (nodal Finset.univ (fun σ : E →ₐ[K] Ω => σ y)).derivative.eval (y:Ω) := by
  classical
  let r (σ : E →ₐ[K] Ω) := C (σ f) * nodal (Finset.univ.erase σ) (fun σ => σ y)
  refine ⟨∑ σ, r σ, (ints v).sum_mem (fun σ _ => mul_mem (C_ints (hf σ)) (poly_int h _)),
    over_fixed _ ?_, ?_⟩
  · intro τ
    rw [map_sum]
    let e : Equiv.Perm (E →ₐ[K] Ω) := AlgEquiv.arrowCongr AlgEquiv.refl τ
    refine Fintype.sum_equiv e _ _ (fun σ => ?_)
    unfold r
    rw [map_mul, poly_aut y τ _ (Finset.univ.erase (e σ)), coe_mapRingHom, map_C]
    · rfl
    · intro ρ
      change _ ↔ e ρ ∈ _
      simp
  · rw [eval_finsetSum, Finset.sum_eq_single_of_mem E.val (Finset.mem_univ _)]
    · unfold r
      rw [eval_mul, eval_C]
      exact congrArg ((f:Ω) * ·) (eval_nodal_derivative_eval_node_eq
        (v := fun σ : E →ₐ[K] Ω => σ y) (Finset.mem_univ E.val)).symm
    · intro σ _ ne
      unfold r
      rw [eval_mul, show (y:Ω) = E.val y from rfl,
        eval_nodal_at_node (v := fun σ : E →ₐ[K] Ω => σ y)
          (Finset.mem_erase.mpr ⟨Ne.symm ne, Finset.mem_univ _⟩), mul_zero]
private lemma raw_cert [FiniteDimensional K E] [Infinite (res v K)]
    (c : Clean v K E.toSubfield)
    (h : Bdd v y) (sep : ∀ σ : E →ₐ[K] Ω, σ ≠ E.val → Dist v σ y = 1) :
    RawCert v K E y := by
  classical
  let z (σ : E →ₐ[K] Ω) := σ y
  let p := nodal Finset.univ z
  let d := p.derivative.eval (y:Ω)
  have hd : v d = 1 := by
    change v ((derivative (nodal Finset.univ z)).eval (z E.val)) = 1
    rw [eval_nodal_derivative_eval_node_eq (Finset.mem_univ E.val), eval_nodal, map_prod]
    exact Finset.prod_eq_one fun σ hσ =>
      (v.map_sub_swap ..).trans (sep σ (Finset.mem_erase.mp hσ).1)
  refine ⟨h E.val,⟨p,poly_int h _, over_fixed _ (fun τ => poly_aut y τ _ _ (by simp)),
    monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _),
    eval_nodal_at_node (v := z) (Finset.mem_univ E.val), hd⟩, ?_⟩
  intro f hf
  obtain ⟨a,u,hu,e⟩ := unit_factor c ⟨f,hf⟩
  obtain ⟨g,hg,hg',vg,_⟩ := clip u hu
  obtain ⟨r,ir,orr,er⟩ := q_poly h _ hg'
  obtain ⟨q,iq,oq,eq⟩ := q_poly h _ hg
  refine ⟨_, a.property, r,ir,q,iq,orr,oq,?_⟩
  rw [er,eq,E.coe_mul,mul_assoc]
  have gv : v ((g:Ω)*d) = 1 := by rw [map_mul, vg, hd, one_mul]
  refine ⟨?_,gv,?_⟩
  · rw [map_mul,hu,one_mul]
    exact gv
  rw [mul_div_cancel_right₀ _ ((map_ne_zero v).mp (gv.trans_ne one_ne_zero))]
  exact congrArg Subtype.val e

end

lemma Spherical.solution [IsAlgClosed Ω] [CharZero Ω] [IsAlgClosed K]
    (h : Spherical v K) (w : Ω) (hw : w ∉ K)
    (s : Set Ω) (hs : s.Finite) (hs' : s ⊆ acl (adj K w)) :
    ∃ x t : Ω, x ∉ K ∧ x ∈ acl (adj K w) ∧ RawCert v (adj K x) s t := by
  obtain ⟨L,hL,sL,Lw⟩ := exists_curve hw hs hs'
  obtain ⟨x,hx,hx',c⟩ := hL.coordinate v
  let E := extFld (adj_le hL.sub hx)
  have := hL.fd x hx hx'
  have : Infinite (res v (adj K x)) :=
    Infinite.of_injective _ (Subfield.inclusion (res_mono v (le_adj (K := K)))).injective
  obtain ⟨F⟩ := h.frame hL
  obtain ⟨y,hy,sep⟩ := separate (E := E) le_adj F c
  let : Fintype (E →ₐ[adj K x] Ω) := Fintype.ofFinite _
  obtain ⟨h₁,h₂,h₃⟩ := raw_cert c hy sep
  exact ⟨x,y,hx',Lw hx,h₁,h₂,fun f hf => h₃ f (sL hf)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H
