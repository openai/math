module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
public import OAI.NumberTheory.Transcendence.Deep.PBC.Kummer
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Rings with all monic polynomials split

These arise in proper base change by taking the integral closure in an
algebraically closed field, then passing to the special fiber.

Second half: the binary-cover lemma (`IsAIC.decompose`). This is the key
to vanishing of higher étale mod-`p` cohomology on these affines. The transition construction
was inspired by the Stacks-project style approach to acyclicity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Polynomial PBC

/-- Absolute integral closedness: every nonconstant monic polynomial has a root. -/
def IsAIC (R : Type*) [CommRing R] : Prop :=
  ∀ p : R[X], p.Monic → p.natDegree ≠ 0 → ∃ x : R, p.eval x = 0

namespace IsAIC

variable {R S : Type*} [CommRing R] [CommRing S]

variable (h : IsAIC R)

section
include h

private theorem root_of_lifts {f : R →+* S} {p : S[X]} (hl : p ∈ lifts f)
    (hm : p.Monic) (hd : p.natDegree ≠ 0) : ∃ x : S, p.eval x = 0 := by
  obtain ⟨q, rfl, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  obtain ⟨x, hx⟩ := h q hqm (hqd.trans_ne hd)
  exact ⟨f x, by rw [eval_map_apply, hx, map_zero]⟩

theorem of_surjective (f : R →+* S) (hf : Function.Surjective f) : IsAIC S :=
  fun p => h.root_of_lifts (f := f) (map_surjective f hf p)

theorem localization (M : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization M A] : IsAIC A := by
  intro p hm hd
  have hl := IsLocalization.scaleRoots_commonDenom_mem_lifts M p (by simp [hm.leadingCoeff])
  obtain ⟨x, hx⟩ := h.root_of_lifts hl ((monic_scaleRoots_iff _).mpr hm)
    ((natDegree_scaleRoots ..).trans_ne hd)
  have hu := IsLocalization.map_units A (IsLocalization.commonDenom M p.support p.coeff)
  obtain ⟨y, rfl⟩ := hu.dvd (a := x)
  exact ⟨y, (hu.pow p.natDegree).mul_left_cancel (by rw [← scaleRoots_eval_mul, hx, mul_zero])⟩

theorem eval_surjective {q : R[X]} (hm : q.Monic) (hd : q.natDegree ≠ 0) :
    Function.Surjective (fun x => q.eval x) := by
  intro y
  have hd' := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
  simpa [sub_eq_zero] using h (q - C y) (hm.sub_of_left (degree_C_le.trans_lt hd'))
    (natDegree_sub_C.trans_ne hd)

theorem pow_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : R => x ^ n) := by
  intro y
  nontriviality R
  simpa using h.eval_surjective (monic_X_pow n) ((natDegree_X_pow ..).trans_ne hn) y

theorem exists_kummer (p : ℕ) [Fact p.Prime] : Nonempty (Kummer p R) := by
  cases subsingleton_or_nontrivial R
  · exact ⟨⟨0, Subsingleton.elim ..⟩⟩
  · obtain ⟨ζ, hζ⟩ := h _ (cyclotomic.monic p R) (natDegree_pos_iff_degree_pos.mpr
      (degree_cyclotomic_pos p R (NeZero.pos p))).ne'
    exact ⟨⟨ζ, by simpa [cyclotomic_prime, eval_finsetSum] using hζ⟩⟩

theorem kummer_surjective {p : ℕ} [Fact p.Prime] (K : Kummer p R) :
    Function.Surjective K.P := by
  intro y
  nontriviality R
  exact h.eval_surjective K.monic (K.natDegree_poly.trans_ne (NeZero.ne p)) y

theorem monic_induction (P : R[X] → Prop) (one : P 1)
    (mul : ∀ x q, q.Monic → P q → P ((X - C x) * q))
    (p : R[X]) (hp : p.Monic) : P p := by
  induction hd : p.natDegree generalizing p with
  | zero => rwa [eq_one_of_monic_natDegree_zero hp hd]
  | succ n ih =>
    cases subsingleton_or_nontrivial R
    · rwa [Subsingleton.elim p 1]
    obtain ⟨x, hx⟩ := h p hp (hd.trans_ne n.succ_ne_zero)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hx
    have hq := (monic_X_sub_C x).of_mul_monic_left hp
    rw [(monic_X_sub_C x).natDegree_mul hq, natDegree_X_sub_C] at hd
    exact mul x q hq (ih q hq (by omega))

theorem splits {p : R[X]} (hp : p.Monic) : p.Splits :=
  h.monic_induction Splits Splits.one (fun x _ _ => (Splits.X_sub_C x).mul) p hp

/-- Hensel lifting at any prime, without simplicity. -/
theorem lift_root {I : Ideal R} (hI : I.IsPrime) {p : R[X]} (hp : p.Monic) (x : R) :
    p.eval x ∈ I → ∃ y, p.eval y = 0 ∧ y - x ∈ I := by
  refine h.monic_induction (fun q => q.eval x ∈ I → ∃ y, q.eval y = 0 ∧ y - x ∈ I)
    ?_ ?_ p hp
  · simp [hI.one_notMem]
  · intro y q _ ih
    rw [eval_mul, eval_sub, eval_X, eval_C]
    intro hx
    rcases hI.mem_or_mem hx with hy | hq
    · exact ⟨y, by simp, neg_sub x y ▸ I.neg_mem hy⟩
    · obtain ⟨z, hz, hz'⟩ := ih hq
      exact ⟨z, by simp [hz], hz'⟩

theorem henselianLocalRing [IsLocalRing R] : HenselianLocalRing R where
  is_henselian _ hp x hx _ := h.lift_root inferInstance hp x hx

end

theorem iff_isAlgClosed (F : Type*) [Field F] : IsAIC F ↔ IsAlgClosed F :=
  ⟨fun hf => IsAlgClosed.of_exists_root F (fun p hm hi => hf p hm hi.natDegree_pos.ne'),
   fun _ p _ hd => IsAlgClosed.exists_root p
     (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'⟩

theorem residueField [IsLocalRing R] (h : IsAIC R) :
    IsAlgClosed (IsLocalRing.ResidueField R) :=
  (iff_isAlgClosed _).mp <| h.of_surjective _ IsLocalRing.residue_surjective

theorem of_isIntegrallyClosedIn [Algebra R S] [IsIntegrallyClosedIn R S]
    (hS : IsAIC S) : IsAIC R := by
  intro p hm hd
  nontriviality R
  have hinj := IsIntegralClosure.algebraMap_injective R R S
  have : Nontrivial S := hinj.nontrivial
  obtain ⟨x, hx⟩ := hS _ (hm.map (algebraMap R S)) ((hm.natDegree_map _).trans_ne hd)
  have : IsIntegral R x := ⟨p, hm, (eval_map_algebraMap p x).symm.trans hx⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral this
  exact ⟨y, hinj (by rw [map_zero, ← eval_map_apply]; exact hx)⟩

end IsAIC

namespace PBC

/-! ## Locally constant functions and Kummer kernel -/

variable {R A B D : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing D]

/-- Mayer-Vietoris decomposition of locally constant functions. -/
def Decomposable (p : ℕ) (f : A →+* D) (g : B →+* D) : Prop :=
  ∀ h : LocallyConstant (PrimeSpectrum D) (ZMod p),
    ∃ a : LocallyConstant (PrimeSpectrum A) (ZMod p),
      ∃ b : LocallyConstant (PrimeSpectrum B) (ZMod p),
        ∀ P, h P = a (PrimeSpectrum.comap f P) + b (PrimeSpectrum.comap g P)

variable {p : ℕ} [Fact p.Prime]

namespace Kummer

/-- A kernel element defines a locally constant function by reduction at primes. -/
theorem exists_lc (K : Kummer p R) {x : R} (hx : K.P x = 0) :
    ∃ h : LocallyConstant (PrimeSpectrum R) (ZMod p),
      ∀ Q, x - K.e (h Q) ∈ Q.asIdeal := by
  let q (Q : PrimeSpectrum R) := Ideal.Quotient.mk Q.asIdeal
  have (Q : PrimeSpectrum R) : ∃ i, q Q x = (K.map (q Q)).e i := by
    apply ((K.map (q Q)).P_eq_zero_iff _).mp
    rw [← map_P, hx, map_zero]
  choose h hh using this
  have spec Q i : h Q = i ↔ x - K.e i ∈ Q.asIdeal := by
    rw [← Ideal.Quotient.eq]
    change h Q = i ↔ q Q x = q Q (K.e i)
    rw [hh, map_e, (K.map _).e_injective.eq_iff]
  refine ⟨⟨h, ?_⟩, fun Q => (spec Q _).mp rfl⟩
  intro s
  have : (h ⁻¹' s)ᶜ = ⋃ i ∈ sᶜ, PrimeSpectrum.zeroLocus {x - K.e i} := by
    ext Q
    simp [PrimeSpectrum.mem_zeroLocus, ← spec Q]
  rw [← isClosed_compl_iff, this]
  exact (Set.toFinite _).isClosed_biUnion (fun _ _ => PrimeSpectrum.isClosed_zeroLocus _)

omit [Fact p.Prime] in
private theorem map_mem (f : A →+* D) {K : Kummer p A} {k : Kummer p D} (hf : K.map f = k)
    (Q : PrimeSpectrum D) {x : A} {i : ZMod p}
    (hx : x - K.e i ∈ (PrimeSpectrum.comap f Q).asIdeal) :
    Ideal.Quotient.mk Q.asIdeal (f x) = (k.map (Ideal.Quotient.mk Q.asIdeal)).e i := by
  rw [← map_e, Ideal.Quotient.eq, ← hf, ← map_e, ← map_sub]
  exact hx

private theorem lc_sum {X : Type*} [TopologicalSpace X] (x : X)
    (a : ZMod p → LocallyConstant X (ZMod p)) : (∑ i, a i) x = ∑ i, (a i) x :=
  map_sum (LocallyConstant.evalRingHom x) a Finset.univ

/-- To get decomposition it suffices to write any idempotent as deformed sum
of kernel elements. -/
theorem decomposable (f : A →+* D) (g : B →+* D)
    (Ka : Kummer p A) (Kb : Kummer p B) (K : Kummer p D)
    (ha : Ka.map f = K) (hb : Kb.map g = K)
    (split : ∀ d : D, IsIdempotentElem d →
      ∃ x y, Ka.P x = 0 ∧ Kb.P y = 0 ∧ d = K.op (f x) (g y)) :
    Decomposable p f g := by
  intro h
  have hsplit (i : ZMod p) :
      ∃ (a : LocallyConstant (PrimeSpectrum A) (ZMod p))
        (b : LocallyConstant (PrimeSpectrum B) (ZMod p)), ∀ Q,
        a (PrimeSpectrum.comap f Q) + b (PrimeSpectrum.comap g Q) =
          if h Q = i then 1 else 0 := by
    obtain ⟨d, hd, hd'⟩ := PrimeSpectrum.isClopen_iff.mp (h.isLocallyConstant.isClopen_fiber i)
    obtain ⟨x, y, hx, hy, hxy⟩ := split d hd
    obtain ⟨a, ha'⟩ := Ka.exists_lc hx
    obtain ⟨b, hb'⟩ := Kb.exists_lc hy
    refine ⟨a, b, fun Q => (K.map (Ideal.Quotient.mk Q.asIdeal)).e_injective ?_⟩
    rw [e_add, ← map_mem f ha Q (ha' _), ← map_mem g hb Q (hb' _), ← map_op, ← hxy]
    have : h Q = i ↔ Ideal.Quotient.mk Q.asIdeal d ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← PrimeSpectrum.mem_basicOpen]
      exact Set.ext_iff.mp hd' Q
    split
    · rw [e_one]
      exact (IsIdempotentElem.iff_eq_zero_or_one.mp (hd.map _)).resolve_left (this.mp ‹_›)
    · rw [e_zero]
      exact not_not.mp (this.not.mp ‹_›)
  choose a b hab using hsplit
  refine ⟨∑ i, i • a i, ∑ i, i • b i, ?_⟩
  intro Q
  rw [lc_sum, lc_sum, ← Finset.sum_add_distrib]
  simp [LocallyConstant.smul_apply, ← mul_add, hab, mul_ite]

end Kummer

/-! ## The binary lemma -/

open IsLocalization

namespace Kummer

omit [Fact p.Prime] in
/-- Given an idempotent after localization, we can extend `u*d` provided `u` clears
denominators, preserving invertibility of direction. -/
private theorem clearing [Algebra R D] (y : R) [Away y D]
    (K : Kummer p R) {d : D} (hd : IsIdempotentElem d) :
    ∃ n : ℕ, ∀ u : R, y ^ n ∣ u → IsUnit (K.dir u) →
      ∃ a : R, algebraMap R D a = algebraMap R D u * d ∧ IsUnit (K.dir a) := by
  obtain ⟨n, t, ht⟩ := Away.surj y d
  refine ⟨n + 1, ?_⟩
  rintro u ⟨v, hv⟩ hu
  let a := t * v * y
  have ha : algebraMap R D a = algebraMap R D u * d := by
    simp only [a, hv, pow_succ, map_mul, map_pow, ← ht]
    ring
  refine ⟨a, ha, ?_⟩
  have : IsUnit (algebraMap R D (K.dir a)) := by
    rw [map_dir, ha]
    exact isUnit_dir_mul_idem _ hd (K.map_dir (algebraMap R D) u ▸ hu.map (algebraMap R D))
  obtain ⟨k, hk⟩ := (Away.algebraMap_isUnit_iff y).mp this
  have hcop : IsCoprime (K.dir a) y :=
    ⟨1, - (K.L * (t * v)), by unfold a dir; ring⟩
  exact hcop.pow_right.isUnit_of_dvd hk

omit [Fact p.Prime] in
private theorem clearing_map (K : Kummer p R) (y : R) (T : Type*) [CommRing T]
    [Algebra R T] [Algebra R D] [Algebra T D] [IsScalarTower R T D]
    [Away (algebraMap R T y) D] {d : D} (hd : IsIdempotentElem d) :
    ∃ n : ℕ, ∀ u : R, y ^ n ∣ u → IsUnit (K.dir u) →
      ∃ a : T, algebraMap T D a = algebraMap R D u * d ∧
        IsUnit ((K.map (algebraMap R T)).dir a) := by
  obtain ⟨n, hn⟩ := (K.map (algebraMap R T)).clearing (algebraMap R T y) hd
  refine ⟨n, fun u hu hu' => ?_⟩
  rw [IsScalarTower.algebraMap_apply R T D]
  apply hn
  · rw [← map_pow]
    exact map_dvd _ hu
  · rw [← map_dir]
    exact hu'.map _

end Kummer

variable [Algebra R A] [Algebra R B] [Algebra R D]
  [Algebra A D] [Algebra B D] [IsScalarTower R A D] [IsScalarTower R B D]

private theorem glue_aux (x : R) [Away x A] [Away (algebraMap R B x) D]
    {a : A} {b : B} (hab : algebraMap A D a = algebraMap B D b) :
    ∃ (n : ℕ) (r : R), algebraMap R A r = algebraMap R A (x ^ n) * a ∧
      algebraMap R B r = algebraMap R B (x ^ n) * b := by
  obtain ⟨m, s, hs⟩ := Away.surj x a
  rw [mul_comm, ← map_pow] at hs
  have heq : algebraMap B D (algebraMap R B s) =
      algebraMap B D (algebraMap R B (x ^ m) * b) := by
    rw [map_mul, ← hab, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R A D s,
      IsScalarTower.algebraMap_apply R A D (x ^ m), ← map_mul, hs]
  obtain ⟨k, hk⟩ := Away.exists_of_eq (algebraMap R B x) heq
  refine ⟨k + m, x ^ k * s, ?_, ?_⟩
  · rw [map_mul, pow_add, map_mul, mul_assoc, hs]
  · rw [map_mul, pow_add, map_mul, map_pow, mul_assoc, hk]

variable {x y : R} [Away x A] [Away y B]
  [Away (algebraMap R A y) D] [Away (algebraMap R B x) D]

private theorem glue (hxy : IsCoprime x y) {a : A} {b : B}
    (hab : algebraMap A D a = algebraMap B D b) :
    ∃ r : R, algebraMap R A r = a ∧ algebraMap R B r = b := by
  obtain ⟨m, r, hra, hrb⟩ := glue_aux x hab
  obtain ⟨n, s, hsb, hsa⟩ := glue_aux y hab.symm
  obtain ⟨u, v, huv⟩ := hxy.pow (m := m) (n := n)
  refine ⟨u * r + v * s, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, hra, hsa]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add,
      huv, map_one, one_mul]
  · rw [map_add, map_mul, map_mul, hrb, hsb]
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add,
      huv, map_one, one_mul]

variable (p A B D)

open Kummer in
/-- Binary-cover lemma: over an AIC ring, locally constant mod-`p` functions on
the overlap in a two-element principal cover always split as a sum. -/
theorem _root_.OAI.NumberTheory.Transcendence.Deep.IsAIC.decompose
    (h : IsAIC R) (hxy : IsCoprime x y) :
    Decomposable p (algebraMap A D) (algebraMap B D) := by
  obtain ⟨K⟩ := h.exists_kummer p
  let Ka := K.map (algebraMap R A)
  let Kb := K.map (algebraMap R B)
  let k := K.map (algebraMap R D)
  have ha : Ka.map (algebraMap A D) = k :=
    Kummer.ext (IsScalarTower.algebraMap_apply R A D K.ζ).symm
  have hb : Kb.map (algebraMap B D) = k :=
    Kummer.ext (IsScalarTower.algebraMap_apply R B D K.ζ).symm
  refine decomposable _ _ Ka Kb k ha hb ?_
  intro d hd
  -- Using transitions that clear denominators, arrange
  -- a = b ⋆ d on the overlap, with a, b both deformed units.
  obtain ⟨n, hn⟩ := K.clearing_map y A hd
  obtain ⟨m, hm⟩ := K.clearing_map x B hd
  obtain ⟨u, v, hu, hv, hu', hv', huv⟩ :=
    K.transition (hxy.pow (m := m) (n := n)) (h.pow_surjective (NeZero.ne p))
  obtain ⟨a, ha₁, ha₂⟩ := hn u hu hu'
  obtain ⟨b, hb₁, hb₂⟩ := hm v hv hv'
  have hab : algebraMap A D a = k.op (algebraMap B D b) d := by
    rw [ha₁, hb₁, huv, map_op, op_mul_idem _ hd, map_one, one_mul, op_comm]
  -- Hence P(a) and P(b) glue; extract a deformed root globally.
  have heq : algebraMap A D (Ka.P a) = algebraMap B D (Kb.P b) := by
    rw [map_P, map_P, ha, hb, hab, P_op, k.P_idem hd, mul_zero, add_zero]
  obtain ⟨r, hra, hrb⟩ := glue hxy heq
  obtain ⟨z, rfl⟩ := h.kummer_surjective K r
  have hza : Ka.P (algebraMap R A z) = Ka.P a :=
    (K.map_P _ z).symm.trans hra
  have hzb : Kb.P (algebraMap R B z) = Kb.P b :=
    (K.map_P _ z).symm.trans hrb
  have hz : IsUnit (Ka.dir (algebraMap R A z)) := by
    rw [isUnit_dir_iff, hza, ← isUnit_dir_iff]
    exact ha₂
  -- Dividing against z produces the desired decomposition.
  obtain ⟨s, hs, hsa⟩ := Ka.fiber hz hza
  obtain ⟨t, ht, htb⟩ := Kb.fiber hb₂ hzb.symm
  have hb' : IsUnit (k.dir (algebraMap B D b)) := by
    rw [← hb, ← map_dir]
    exact hb₂.map _
  refine ⟨s, t, hs, ht, ?_⟩
  rw [op_comm]
  apply k.cancel hb'
  rw [← hab, ← op_assoc, ← hsa, map_op, ha]
  congr 1
  rw [← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply R B D, ← htb, map_op, hb]

end PBC

end OAI.NumberTheory.Transcendence.Deep
