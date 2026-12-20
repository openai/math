module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Meter

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

variable (hq : q ≠ p) {r : LRes p q} (Y : Lifting r)

lemma two_red : Reduces (2 : QL p) 2 := by simpa using Reduces.natCast (p := p) 2

lemma reduced_two {i} (h : Y.tr i = 2) : r.tr i = 2 :=
  (Y.reduces_tr i).unique (by rw [h]; exact two_red)

lemma ur (ht : Y.Tame) (e : Y.rho (tau q) = 1) : Y.Ur := by
  intro _ hi
  exact spread hi (isClosed_eq Y.continuous continuous_const) fun n w hw => by
    rw [map_mul,map_pow,e,ht w hw,one_pow,one_mul]

lemma ur_r (ht : r.Tame) (e : r.rho (tau q) = 1) : r.Ur :=
  fun _ hi => spread hi (isClosed_eq r.continuous continuous_const) fun n w hw => by
    rw [map_mul,map_pow,e,ht w hw,one_pow,one_mul]

lemma scalar_of_ur (hu : r.Ur) : r.ScalarI :=
  fun w hw => ⟨1, by rw [one_smul, hu w hw]⟩

include hq

lemma scalar (hm : r.Mild) (hs : r.ScalarI) : r.Ur := by
  obtain ⟨ht,hne⟩ := hm (fun w hw => hs w (wild_le_inertia q hw))
  refine ur_r ht ((Two.signed (det hq r (tau_mem q)) (hs _ (tau_mem q))).resolve_right fun e =>
    hne (by rw [Resid.tr, e, Matrix.trace_neg, Two.tr_one]))

lemma monodromy (h : Y.profile = fun _ => 2) :
    (Y.rho (tau q) - 1)^2 = 0 ∧
    Y.rho (frob q) * (Y.rho (tau q) - 1) =
      (q.val : QL p) • ((Y.rho (tau q) - 1) * Y.rho (frob q)) := by
  have hs := Two.tr_two (detY hq Y (tau_mem q)) (two Y h (tau_mem q))
  refine ⟨hs,?_⟩
  rw [mul_sub,mul_one,← map_mul, frob_mul_tau,map_mul,map_pow,Two.pow_unip hs,
    add_mul,one_mul,add_sub_cancel_left,smul_mul_assoc]

lemma two_st (h : Y.profile = fun _ => 2) (hu : ¬Y.Ur) : Y.St := by
  obtain ⟨hs,he⟩ := monodromy hq Y h
  have hn : Y.rho (tau q) - 1 ≠ 0 := sub_ne_zero.mpr fun e =>
    hu (ur Y (tame_of_two hq Y h) e)
  have hd : (Y.rho (frob q)).det = (q.val : QL p) := by
    rw [Y.det,locCyc, MonoidHom.comp_apply,cycl_frob hq.symm,map_natCast]
  have hh := Two.critical hs hn he
  rw [hd,mul_comm _ (q.val : QL p)] at hh
  have ht := mul_left_cancel₀ (Nat.cast_ne_zero.mpr q.2.ne_zero) hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with e|e
  · exact ⟨1,h,by simpa [Lifting.tr] using e⟩
  · exact ⟨-1,h,by simpa [Lifting.tr] using e⟩

lemma st_column {s} (h : Y.StSign s) :
    Y.rho (frob q) * (Y.rho (tau q) - 1) =
      (((s : ℤ) : QL p) * q.val) • (Y.rho (tau q) - 1) := by
  obtain ⟨hs,he⟩ := monodromy hq Y h.1
  apply (smul_right_inj (show (q.val : QL p) + 1 ≠ 0 from by
    exact_mod_cast q.val.succ_ne_zero)).mp
  rw [he, smul_comm, Two.edge hs he, ← Lifting.tr, h.2]
  module

lemma infinite_profile (hm : r.Mild) (hf : ¬Y.FinIn) :
    Y.profile = fun _ => 2 := by
  let g := tau q ^ last p q
  have hg := last_r r (tau q)
  have d := detY hq Y ((inertia q).pow_mem (tau_mem q) (last p q))
  have hs : (Y.rho g - 1)^2 = 0 := Two.tr_two d
    (by rw [map_pow]; exact last_two hq Y (tau_mem q))
  have hn : Y.rho g - 1 ≠ 0 := sub_ne_zero.mpr fun e =>
    hf (finite_of_tau hq Y (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨last p q,last_pos,by rw [← map_pow]; exact e⟩))
  have scalar_w : r.ScalarW := by
    intro w hw
    have dw := detY hq Y (wild_le_inertia q hw)
    have comm : Commute (Y.rho w) (Y.rho g - 1) :=
      (commutes hq Y hg hw).symm.sub_right (Commute.one_right _)
    have wf := wild_finite hq Y hw
    rcases Two.double_root hs hn comm.eq dw with e|e
    · exact ⟨1,(Y.reduction w).unique (by rw [one_smul, Two.finite_pos dw wf e]; exact .one)⟩
    · exact ⟨-1,(Y.reduction w).unique
        (by rw [neg_one_smul, Two.finite_minus dw wf e]; exact MatRed.one.neg)⟩
  obtain ⟨ht,hne⟩ := hm scalar_w
  refine (tame_two hq Y (tame hq Y ht) ?_).1
  have comm : Commute (Y.rho (tau q)) (Y.rho g - 1) :=
    (((Commute.refl _).pow_right _).map Y.rho).sub_right (Commute.one_right _)
  exact (Two.double_root hs hn comm.eq (detY hq Y (tau_mem q))).resolve_right fun e =>
    hne ((Y.reduces_tr _).unique (by rw [Lifting.tr,e]; exact two_red.neg))

lemma dichotomy (hm : r.Mild) : Y.FinIn ∨ Y.Strict := by
  refine or_iff_not_imp_left.mpr fun hf => ?_
  have hu : ¬Y.Ur := fun h => hf h.finIn
  exact ⟨two_st hq Y (infinite_profile hq Y hm hf) hu, hu⟩

lemma wild_finIn (hm : r.Mild) (ht : ¬r.Tame) : Y.FinIn := by
  by_contra hf
  exact ht (tame_of_two hq Y (infinite_profile hq Y hm hf)).res
