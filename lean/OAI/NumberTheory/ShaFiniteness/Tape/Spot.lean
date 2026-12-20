module

public import OAI.NumberTheory.ShaFiniteness.Tape.Bezout

/-!
# Place splitting

Project each digit to the individual vertical places using finite-cost CRT
representatives.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj OAI.NumberTheory.RankCircuits
variable {p : Nat.Primes}

namespace Script
variable (D : Script) (v : VPlace D.K p) (d : ℝ)

theorem exists_spotOp :
    ∃ f : D.R, f.Good D.n ∧ f.Scalar ∧ (1-f).DivAt D.n v.rep d ∧
      ∀ w : VPlace D.K p, w ≠ v → f.DivAt D.n w.rep d := by
  have hd : d ≤ max d 0 := le_max_left ..
  obtain ⟨f,hs,hf,_,l,r⟩ := Op.crt_one (S := D.S) (G := Gate) v.rep D.n (le_max_right d 0)
  exact ⟨f,hf,hs,l.mono hd,fun w h => (r w.rep (by simpa)).mono hd⟩

def spotOp : D.R := (D.exists_spotOp v d).choose

theorem spotGood : (D.spotOp v d).Good D.n := (D.exists_spotOp v d).choose_spec.1

theorem spotScalar : (D.spotOp v d).Scalar := (D.exists_spotOp v d).choose_spec.2.1

theorem spotHere : (1 - D.spotOp v d).DivAt D.n v.rep d :=
  (D.exists_spotOp v d).choose_spec.2.2.1

theorem spotElse {w} (h : w ≠ v) : (D.spotOp v d).DivAt D.n w.rep d :=
  (D.exists_spotOp v d).choose_spec.2.2.2 w h

end Script

namespace Square
variable {D : Script} (S : Square D) {f g : D.R} {d : ℝ}

theorem lowAct_divAt (hf : f.Good D.n) (h : ∀ v : VPlace D.K p, f.DivAt D.n v.rep d) :
    S.lowAct p d f = 0 := by
  rcases le_total d 0 with hd|hd
  · exact Hom.ext fun _ => (S.subsingleton_V hd).elim ..
  have hg : (D.pow p (-d) * f).Good D.n :=
    hf.div fun w => (h (VPlace.mk w)).congr (VPlace.mk_rep _)
  have e := S.lowAct_mul p d (D.good_pow p hd) hg
  have k : D.pow p d * (D.pow p (-d) * f) = f := Op.qpow_left_neg' ..
  rwa [k,S.lowAct_pow_zero p hd,zero_mul] at e

theorem lowAct_congr (hf : f.Good D.n) (hg : g.Good D.n)
    (h : ∀ v : VPlace D.K p, (f-g).DivAt D.n v.rep d) :
    S.lowAct p d f = S.lowAct p d g := by
  rw [← sub_eq_zero,← S.lowAct_sub p d hf hg,S.lowAct_divAt (hf.sub hg) h]

theorem lowAct_sum (p d) {ι : Type*} {s : Finset ι} {F : ι → D.R}
    (h : ∀ i ∈ s, (F i).Good D.n) :
    S.lowAct p d (∑ i ∈ s, F i) = ∑ i ∈ s, S.lowAct p d (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.lowAct_zero]
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi,S.lowAct_add p d h.1 (Op.good_sum h.2),ih h.2,Finset.sum_insert hi]

/-- Projector of a vertical place. -/
def spot (v : VPlace D.K p) (d : ℝ) := S.lowAct p d (D.spotOp v d)

variable (v : VPlace D.K p)

theorem spot_commute (d) (hf : f.Good D.n) :
    Commute (S.spot v d) (S.lowAct p d f) :=
  S.lowAct_commute p d (D.spotGood v d) hf ((D.spotScalar v d).commute f)

theorem spot_zero (hf : f.Good D.n) (hv : f.DivAt D.n v.rep d) :
    S.spot v d * S.lowAct p d f = 0 := by
  rw [spot, ← S.lowAct_mul p d (D.spotGood v d) hf]
  refine S.lowAct_divAt ((D.spotGood v d).mul hf) (fun w => ?_)
  by_cases e : w = v
  · subst w; exact hv.mul_left ((D.spotGood v d).integralAt _)
  · exact (D.spotElse v d e).mul_right (hf.integralAt _)

theorem spot_congr (hf : f.Good D.n) (hg : g.Good D.n) (hv : (f-g).DivAt D.n v.rep d) :
    S.spot v d * S.lowAct p d f = S.spot v d * S.lowAct p d g := by
  rw [← sub_eq_zero,← mul_sub,← S.lowAct_sub p d hf hg,S.spot_zero v (hf.sub hg) hv]

theorem spot_sq (d) : S.spot v d * S.spot v d = S.spot v d := by
  simpa [spot,S.lowAct_one] using
    (S.spot_congr v Op.good_one (D.spotGood v d) (D.spotHere v d)).symm

theorem ortho_spot (p d) : Ortho (fun v : VPlace D.K p => S.spot v d) where
  sq v := S.spot_sq v d
  mul {v w} h := S.spot_zero v (D.spotGood w d) (D.spotElse w d h)

theorem sum_spot (p d) : ∑ v : VPlace D.K p, S.spot v d = 1 := by
  classical
  have h (v : VPlace D.K p) (_ : v ∈ Finset.univ) := D.spotGood v d
  unfold spot
  rw [← S.lowAct_sum p d h, ← S.lowAct_one p d]
  refine (S.lowAct_congr Op.good_one (Op.good_sum h) fun v => ?_).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← sub_sub]
  exact (D.spotHere v d).sub (Op.divAt_sum fun w hw =>
    D.spotElse w d (Finset.mem_erase.mp hw).1.symm)

theorem lowAct_eq_spot (hf : f.Good D.n)
    (hv : (1-f).DivAt D.n v.rep d)
    (he : ∀ w : VPlace D.K p, w ≠ v → f.DivAt D.n w.rep d) :
    S.lowAct p d f = S.spot v d := by
  refine S.lowAct_congr hf (D.spotGood v d) (fun w => ?_)
  by_cases e : w = v
  · subst w; simpa using (D.spotHere v d).sub hv
  · exact (he w e).sub (D.spotElse v d e)

theorem spot_long {e} (h : d ≤ e) :
    S.lowAct p d (D.spotOp v e) = S.spot v d :=
  S.lowAct_eq_spot v (D.spotGood v e) ((D.spotHere v e).mono h)
    (fun _ k => (D.spotElse v e k).mono h)

theorem low_spot {e} (h : d ≤ e) :
    (S.low p d e).comp (S.spot v e) = (S.spot v d).comp (S.low p d e) := by
  rw [spot,S.low_lowAct p h (D.spotGood v e), S.spot_long v h]

theorem spot_suffix {a b} (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a+d = b) :
    (S.spot v b).comp (S.send (D.pow p d) a b) =
      (S.send (D.pow p d) a b).comp (S.spot v a) := by
  rw [spot,S.lowAct_suffix p ha hd hb (D.spotGood v b),
    S.spot_long v (show a ≤ b by linarith)]

end Square
end OAI.NumberTheory.ShaFiniteness
