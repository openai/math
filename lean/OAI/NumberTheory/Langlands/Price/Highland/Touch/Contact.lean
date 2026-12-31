module

public import OAI.NumberTheory.Langlands.Price.Tangent
import OAI.NumberTheory.Langlands.PhaseCore
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Cut rigidity at tangency
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open CategoryTheory MeasureTheory Filter Topology Set
open Real (pi)

variable {C : TriCat.{0}} {P Q : Price C} {X : C}

structure Touch (P Q : Price C) (X : C) : Prop where
  disp : P.Disp Q (1/2)
  bd : P.BddCharge Q.Z
  equal : (P.tangent Q.Z X).re = Q.mass X
  reg : P.Regular

lemma Touch.piece_eq (h : Touch P Q X) (p : ℝ) :
    turnIm p (Q.Z (P.piece p (p+1) X)) = Q.r p X := by
  let f t := turnIm t (Q.Z (P.piece t (t+1) X))
  have ae : f =ᵐ[volume] fun t => Q.r t X := by
    apply (integral_eq_iff_of_ae_le (h.bd.integrable_turnIm_piece X) (Q.integrable_r X)
      (.of_forall (fun t => h.disp.sends.turnIm_le_r (by norm_num) C.exact_id t X))).mp
    rw [Q.integral_r, ← h.equal, h.bd.tangent_re]
    field_simp [Real.pi_ne_zero]
  have c : ContinuousWithinAt f (Ici p) p := by
    refine continuous_turnIm.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk ?_)
    simp_rw [fun t => h.bd.piece_eq (by linarith : (t : ℝ) ≤ t+1) X]
    exact (h.bd.upper_continuousWithinAt (h.reg X p)).sub
      ((h.bd.upper_continuousWithinAt (h.reg X (p+1))).comp (f := (· + 1))
        (continuousWithinAt_id.add continuousWithinAt_const)
        (fun t ht => add_le_add_left (show p ≤ t from ht) 1))
  by_contra e
  obtain ⟨u,pu,g⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    ((c.prodMk (Q.continuous_r X).continuousWithinAt).tendsto.eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds e))
  have z := measure_mono_null g (ae_iff.mp ae)
  rw [Real.volume_Ico] at z; exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr pu))) z

lemma Touch.edge (h : Touch P Q X) (p : ℝ) :
    turnIm p (Q.Z (P.upper p X)) = Q.D p X := by
  have a := h.piece_eq p
  rw [Q.r_eq, h.bd.piece_eq (by linarith), turnIm_sub, sub_eq_add_neg, ← turnIm_add_one] at a
  have b (q : ℝ) : turnIm q (Q.Z (P.upper q X)) ≤ Q.D q X :=
    h.disp.sends.turnIm_le_D (by norm_num) C.exact_id q X
  linarith [b p,b (p+1)]

lemma Touch.low (h : Touch P Q X) {p A B} (t : P.IsCut p A X B) :
    Q.Low p B := by
  obtain ⟨s,k⟩ := C.exists_susp A
  have high : Q.High p s := Q.high_shift k (h.disp.high t.high) (by linarith)
  have l := Q.D_triangle p (t.ext.rot k)
  rw [Q.D_high high, Q.Z_susp k, turnIm_neg, ← Q.Z_iso t.upper.some, h.edge] at l
  have c := Q.cut p B
  rw [Q.D_eq c] at l
  apply c.low_iff.mpr
  by_contra n
  have b := Q.turnIm_pos (by linarith) ⟨c.high,c.low_A (h.disp.low t.low)⟩ n
  linarith

lemma Touch.cut (h : Touch P Q X) (k : Touch Q P X) {p A B} (t : P.IsCut p A X B) :
    Q.IsCut p A X B := by
  refine ⟨?_,h.low t,t.ext⟩
  have u := Q.cut p X
  obtain ⟨f,_,tf⟩ := t.ext
  obtain ⟨g,_,tg⟩ := u.ext
  obtain ⟨i,e⟩ := P.lift tg (k.low u) t.high f
  obtain ⟨j,r⟩ := Q.lift tf (h.low t) u.high g
  have m : i ≫ j = 𝟙 A :=
    P.lift_ext tf (P.low_mono t.low (by linarith)) t.high (by simp [e,r])
  apply Q.high_of_orth
  intro Y low x
  rw [← Category.id_comp x, ← m, Category.assoc, Q.orth u.high low (j ≫ x), Limits.comp_zero]

end OAI.NumberTheory.Langlands.Price.Highland
