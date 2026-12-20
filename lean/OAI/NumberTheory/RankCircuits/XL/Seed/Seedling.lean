module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Frond
public import OAI.NumberTheory.RankCircuits.XL.Seed.Octagon

import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

/-! From a realized meromorphic setup to Octagon. -/
open North Gal Filter Topology

namespace Frond
variable {r : GRes trio} (w : Frond r)

private lemma sprop : Continuous w.S ∧ (Set.range w.S).Finite := by
  have h {g g'} (e : r.rho g = r.rho g') : w.S g = w.S g' :=
    w.S.eq_iff.mpr ((w.ker _).mpr (r.rho.eq_iff.mp e))
  obtain ⟨f,e⟩ := (Function.factorsThrough_iff w.S).mp @h
  rw [e]
  exact ⟨continuous_of_discreteTopology.comp r.continuous,
    (Set.finite_range f).subset (Set.range_comp_subset_range ..)⟩

private def shoot : GRep trio where
  rho := {
    toFun g := uh (cycl trio g) • w.S g
    map_one' := by simp
    map_mul' x y := by rw [map_mul,map_mul,Units.val_mul,map_mul,mul_smul,
      smul_mul_assoc,mul_smul_comm] }
  continuous := (continuous_uh.comp (Units.continuous_val.comp (continuous_cycl trio))).smul
    w.sprop.1
  det g := by
    change (uh _ • w.S g).det = _
    rw [Matrix.det_smul,Fintype.card_fin,uh_sq,w.det,← cycl₁_val,mul_right_comm,
      ← sq,← Int.cast_pow,tee_sq (Units.ne_zero _),Int.cast_one,one_mul]

private lemma bars : w.shoot.bar = r := by
  refine Resid.ext fun g ↦ ?_
  rw [GRep.bar_rho,← w.red]
  ext i j
  change PadicInt.toZMod (uh _ * _) = _
  rw [map_mul,uh_red (Units.isUnit _),one_mul]
  rfl

private lemma wet {q : Nat.Primes} (ne : q ≠ trio) {g} (hg : g ∈ inertia q) :
    w.shoot.rho (loc q g) = w.S (loc q g) := by
  change uh (cycl trio _) • w.S _ = _
  rw [cycl_unram ne.symm hg,Units.val_one,map_one,one_smul]

private def rootLevel :=
  w.lvl / trio.val ^ w.lvl.factorization trio

private lemma low : 0 < w.rootLevel ∧ ¬ trio.val ∣ w.rootLevel :=
  ⟨Nat.ordCompl_pos _ w.lvl_pos.ne',Nat.not_dvd_ordCompl trio.prop w.lvl_pos.ne'⟩

private lemma expo {q : Nat.Primes} (ne : q ≠ trio) {n : ℕ}
    (h : padicValRat q w.C ≤ n) : w.rootLevel.factorization q ≤ n := by
  have n3 : ¬ q.val ∣ 3 := fun d ↦ ne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.prop trio.prop).mp d))
  rw [rootLevel,Nat.factorization_ordCompl,Finsupp.erase_ne (fun h ↦ ne (Subtype.ext h)),
    lvl,Nat.factorization_mul (by decide) (Int.natAbs_pos.mpr w.num_pos.ne').ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd n3,zero_add]
  by_cases d : q.val ∣ w.C.num.natAbs
  · have u : ¬q.val ∣ w.C.den := by
      intro h
      have g := Nat.dvd_gcd d h
      rw [w.C.reduced.gcd_eq_one] at g
      exact q.prop.ne_one (Nat.eq_one_of_dvd_one g)
    rw [padicValRat_def,padicValInt,← Nat.factorization_def _ q.prop,
      ← Nat.factorization_def _ q.prop,Nat.factorization_eq_zero_of_not_dvd u,
      Nat.cast_zero,sub_zero] at h
    exact_mod_cast h
  rw [Nat.factorization_eq_zero_of_not_dvd d]; exact Nat.zero_le _

private lemma buds [Cottage] (h : w.Realized) :
    Classic.Bud trio w.rootLevel w.shoot.trFr := by
  obtain ⟨f,d,e⟩ := h
  refine Cottage.raise w.low.1 w.lvl_dvd ⟨w.lvl.factorization trio,?_⟩ f d
    (by rw [funext e]; exact w.good) ?_
  · rw [mul_comm]; exact dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self _ trio).symm
  filter_upwards [show ∀ᶠ q in cofinite, q ≠ trio by simp] with q ne
  change (uh (cycl trio _) • w.S _).trace = _
  rw [cycl_frob ne.symm,Matrix.trace_smul,smul_eq_mul]

theorem octagon_of [Cottage]
    (h : ∀ r : GRes trio, r.Adequate → ∃ w : Frond r, w.Realized) :
    Octagon where
  bloom p hp r adeq := by
    obtain rfl : p = trio := Subtype.ext hp
    obtain ⟨w,hw⟩ := h r adeq
    refine ⟨_,_,w.bars,w.low.1,w.low.2,w.buds hw,fun q ne ↦
      ⟨?_,?_,?_,fun t ↦ w.expo ne ((w.cost q ne).2 t)⟩⟩
    · exact w.sprop.2.subset (Set.range_subset_iff.mpr fun g ↦
        ⟨_,(w.wet ne g.prop).symm⟩)
    · intro g hg; rw [w.wet ne hg,w.ker]
    · intro u; have := Nat.eq_zero_of_le_zero (w.expo ne ((w.cost q ne).1 u))
      simpa only [Nat.factorization_eq_zero_iff,q.prop,not_true_eq_false,w.low.1.ne',
        or_false,false_or] using this
