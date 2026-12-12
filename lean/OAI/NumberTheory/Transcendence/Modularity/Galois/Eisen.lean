module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob

/-!
# Auxiliary primes for non-Eisenstein systems

For a good residual representation the following hold:

* `exists_aux`: infinitely many primes ≡ 1 mod any prescribed nonzero modulus,
  but trace ≠ 2.
* `exists_gap`: infinitely many primes ≡ 1 mod p with nonzero gap
  (trace² ≠ 4).

The congruence distinction matters: the latter need not use a Frobenius
near a commutator.

Proof: on the cyclotomic kernel use the Fricke identity and absolute
irreducibility; then apply Frobenius density.

These existence results serve homological and level raising arguments.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

open Filter Topology
namespace GR

open Matrix hiding mul_inv_rev

variable {G A : Type*} [Group G] [CommRing A] {ρ : GR G A}
  (d : ∀ g, ρ.det g = 1)

lemma cayley (X : Matrix (Fin 2) (Fin 2) A) :
    X + X.adjugate = X.trace • (1 : Matrix _ _ A) := by
  rw [adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

include d

lemma sum_inv (g : G) :
    (ρ g).val + (ρ (g⁻¹)).val = ρ.tr g • (1 : Matrix _ _ A) := by
  rw [tr, ← cayley, add_right_inj]
  rw [map_inv]
  apply (ρ g).isUnit.mul_right_inj.mp
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_adjugate, ← det_apply, d,
    Units.val_one, one_smul]

lemma tr_skein (a b : G) :
    ρ.tr (a*b) + ρ.tr (a*b⁻¹) = ρ.tr a * ρ.tr b := by
  rw [tr, tr, map_mul, map_mul, Units.val_mul, Units.val_mul,
    ← trace_add, ← mul_add, sum_inv d, mul_smul_comm, mul_one, trace_smul, smul_eq_mul, mul_comm]
  rfl

omit d in
lemma tr_id (σ : GR G A) : σ.tr 1 = 2 := by simp [tr]

lemma fricke (a b : G) :
    ρ.tr (a*b*a⁻¹*b⁻¹) =
      ρ.tr a^2 + ρ.tr b^2 + ρ.tr (a*b)^2 - ρ.tr a * ρ.tr b * ρ.tr (a*b) - 2 := by
  have h := tr_skein d (a*b) (b*a)
  rw [tr_mul _ b a, mul_inv_rev, ← mul_assoc _ a⁻¹, ← mul_assoc] at h
  have i := tr_skein d (a*b*b) a
  rw [tr_mul _ _ (a⁻¹), ← mul_assoc, inv_mul_cancel_left] at i
  have j := tr_skein d (a*b) b
  rw [mul_inv_cancel_right] at j
  have k := tr_skein d b b
  rw [mul_inv_cancel, tr_id] at k
  linear_combination h - i - ρ.tr a * j + k

omit d in
lemma AbsIrr.exists_triple [Nontrivial A] (h : ρ.AbsIrr) :
    ∃ a b c, ρ.tr (a*b*c) ≠ ρ.tr (b*a*c) := by
  let P (x y z : Matrix (Fin 2) (Fin 2) A) :=
    trace (x*y*z) = trace (y*x*z)
  let f g := (ρ g).val
  have rot {x y z} (e : P x y z) : P y z x := by
    unfold P at *
    rw [trace_mul_comm, ← mul_assoc, e, trace_mul_comm, mul_assoc]
  have step (x y z) (k : ∀ c, P x y (f c)) : P x y z := by
    refine Submodule.span_induction (p := fun z _ => P x y z)
      (s := Set.range f) ?_ ?_ ?_ ?_ ((show Submodule.span A _ = ⊤ from h) ▸ Submodule.mem_top)
    · rintro _ ⟨c, rfl⟩
      exact k c
    · simp [P]
    · unfold P
      intro _ _ _ _ i j
      simp only [mul_add, trace_add, i, j]
    · unfold P
      intro _ _ _ i
      simp only [mul_smul_comm, trace_smul, i]
  by_contra! e
  have all (x y z) : P x y z :=
    step x y z fun c => rot (step _ _ _ fun b => rot (step _ _ _ fun a => rot (by
      simpa only [P, f, tr, map_mul, Units.val_mul] using e a b c)))
  simpa [P, single_mul_single_of_ne] using all (single 0 1 1) (single 1 0 1) (single 0 0 1)

variable [IsDomain A]

lemma AbsIrr.exists_tr_comm (h : ρ.AbsIrr) :
    ∃ a b, ρ.tr (a*b*a⁻¹*b⁻¹) ≠ 2 := by
  by_contra! e
  have inv {x} (hx : ρ.tr x = 2) (y) : ρ.tr (x*y) = ρ.tr y := by
    have i := fricke d x y
    rw [e, hx] at i
    suffices (ρ.tr (x*y) - ρ.tr y)^2 = 0 by simpa [sub_eq_zero] using this
    linear_combination -i
  obtain ⟨a, b, c, hne⟩ := h.exists_triple
  apply hne
  convert inv (e a b) (b*a*c) using 2
  group

omit d in
private lemma half {x y : A} (hx : x^2 = 4) (hy : y^2 = 4) (e : y+x = 4) : x = 2 := by
  have : y = 4-x := eq_sub_of_add_eq e
  subst y
  suffices (x-2)^3 = 0 by simpa [sub_eq_zero] using this
  linear_combination (x-4)*hx - 2*hy

lemma AbsIrr.exists_reg (h : ρ.AbsIrr) : ∃ g, ρ.tr g ^ 2 ≠ 4 := by
  by_contra! e
  obtain ⟨a, b, ne⟩ := h.exists_tr_comm d
  refine ne (half (e _) (e (a*b*a⁻¹*b)) ?_)
  rw [tr_skein d, tr_conj, ← sq, e]

end GR

namespace Res.Good
variable {p : Primes} {ρ : Res p} (h : ρ.Good)
include h

lemma det_ker (x : (cycQ p).ker) :
    GR.det (ρ.comp (cycQ p).ker.subtype) x = 1 := by
  change ρ.det x = 1
  rw [h.det_cyc, cycMod, MonoidHom.comp_apply, (cycQ p).mem_ker.mp x.prop, map_one]

variable [FrobeniusDensity]

lemma transfer_trace {A : Type*} [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (χ : GQ →* A) (hc : Continuous χ) (x : GQ) :
    ∃ᶠ q in cofinite, ρ.tr (FrobQ q) = ρ.tr x ∧ χ (FrobQ q) = χ x := by
  have t := ((GR.continuous_tr h.continuous).prodMk hc).tendsto x
  rw [nhds_discrete (ZMod p × A)] at t
  refine (frequently_FrobQ (t singleton_mem_pure)).mono ?_
  rintro q ⟨g, hg⟩
  simpa [GR.tr_conj] using hg

lemma exists_aux (P : Primes → Prop) (hp : ∀ᶠ q in cofinite, P q)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ q, P q ∧ q.val ≡ 1 [MOD n] ∧ ρ.tr (FrobQ q) ≠ 2 := by
  obtain ⟨x, y, ne⟩ := h.strong.exists_tr_comm h.det_ker
  let : NeZero n := ⟨hn⟩
  have big : Tendsto (fun q : Primes => q.val) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite
  obtain ⟨q, ⟨ht, hm⟩, hp', hq⟩ :=
    ((h.transfer_trace (modCyc n) (continuous_modCyc n)
        (x.val*y.val*x.val⁻¹*y.val⁻¹)).and_eventually
      (hp.and (big.eventually (eventually_gt_atTop n)))).exists
  refine ⟨q, hp', ?_, ht ▸ (show ρ.tr _ ≠ 2 from ne)⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← modCyc_FrobQ
    (fun hd => hq.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)), hm]
  simp

lemma exists_gap (P : Primes → Prop) (hp : ∀ᶠ q in cofinite, P q) :
    ∃ q, P q ∧ (q.val : ZMod p) = 1 ∧
      ρ.tr (FrobQ q)^2 ≠ (q.val + 1 : ZMod p)^2 ∧ ρ.gap q ≠ 0 := by
  obtain ⟨x, ne⟩ := h.strong.exists_reg h.det_ker
  change ρ.tr x.val ^ 2 ≠ 4 at ne
  obtain ⟨q, ⟨ht, hd⟩, hp', hq⟩ :=
    ((h.transfer_trace ρ.det (GR.continuous_det h.continuous) x.val).and_eventually
      (hp.and (eventually_cofinite_ne p))).exists
  replace hd : ρ.det (FrobQ q) = 1 := hd.trans (h.det_ker x)
  have one : (q.val : ZMod p) = 1 := by
    simpa [h.det_cyc, cycMod, cycQ_FrobQ hq] using congrArg Units.val hd
  have four : (q.val + 1 : ZMod p)^2 = 4 := by rw [one]; ring
  refine ⟨q, hp', one, by rwa [ht, four], ?_⟩
  rwa [GR.gap, hd, four, one, inv_one, Units.val_one, one_mul, mul_one, sub_ne_zero, ht]

end Res.Good
end OAI.NumberTheory.Transcendence.Modularity
