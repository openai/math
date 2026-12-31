module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dome
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittDepth

/-!
# Dial coordinates in a season
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
variable {f : Fan S} {T : Trait S} {N : Precision S}


lemma Trait.dvd_offset (T : Trait S) (N : Precision S)
    {A : Type} [CommRing A] [Algebra R.k A]
    (t : A) (v : S.Panel → A) (i) :
    t ∣ T.offset N t v i := by
  let f : A →ₐ[R.k] A ⧸ Ideal.span {t} := Ideal.Quotient.mkₐ _ _
  apply dvd_add
  · have ht : f t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h : f (T.eval t i) = 0 := by rw [T.map_eval,ht,T.eval_zero]; rfl
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  · refine dvd_mul_of_dvd_left ?_ _
    cases N i with
    | none => exact dvd_zero _
    | some n => exact dvd_pow_self t n.pos.ne'

/-- A tiny fractional power of the wall parameter, functorial in
perfect rings. -/
def Fan.sprout (f : Fan S) {A : Type} [CommMonoid A] [PerfectRing A R.p] (t : A) :=
  (powMulEquiv A (R.p ^ f.k)).symm t

lemma Fan.sprout_pow (f : Fan S) {A : Type} [CommMonoid A] [PerfectRing A R.p] (t : A) :
    (f.sprout t)^f.P = t := powMulEquiv_symm_pow_p A (R.p ^ f.k) t

namespace Season

variable (e : Season f F)

def factor (i : R.I) (j : (S.profile i).Panel) :=
  (f.sprout e.t ^ (f.b ⟨i,j⟩ : ℕ)) ^ e.n


variable {e}

lemma Active.exp (h : e.Active T N) : ‖e.t‖ = Real.exp (-e.L) := by
  rw [L,neg_neg,Real.exp_log (norm_pos_iff.mpr h.nonzero)]

lemma Active.sprout (h : e.Active T N) : ‖f.sprout e.t‖ = Real.exp (-(f.step * e.L)) := by
  rw [← pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le f.P_pos.ne',
    ← norm_pow, Fan.sprout_pow, h.exp, ← Real.exp_nat_mul, mul_neg, Fan.step,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr f.P_pos.ne')]

lemma Active.dial (h : e.Active T N) (i : R.I) :
    Tags.Dial (P := S.profile i) (fun j => e.C.tag ⟨i,j⟩)
      (f.depths e.start i) (e.factor i) e.L := by
  have n : (f.P : ℝ) ≤ e.n := by exact_mod_cast h.large
  refine ⟨h.L_pos, ?_, fun j => f.le_depths n h.L_pos.le i _,
    f.prev_margin n h.L_pos.le i, ?_, f.depths_native h.start_pos _⟩
  · intro j
    obtain ⟨v,q⟩ := h.tag
    obtain ⟨z,d⟩ := T.dvd_offset N e.t v ⟨i,j⟩
    rw [q, d, sub_right_comm, sub_self, zero_sub]
    refine neg_mem (Contact.depth_teich.mpr ?_)
    rw [norm_mul, ← h.exp]
    exact mul_le_of_le_one_right (norm_nonneg _) (unitBall.norm_le_one _)
  · intro j
    rw [factor, norm_pow,norm_pow,h.sprout, ← Real.exp_nat_mul,← Real.exp_nat_mul,
        start,radius,f.depths_radius_scale,Fan.b]
    congr 1; ring


variable (e)

/-- Perturb the central frame by the given dial variables. -/
def turn (x : e.C.Framed) (v : ∀ i, (S.profile i).SliceIdx → F.W) :
    e.C.Framed :=
  fun i => Tags.Framed.turn (x i) (e.factor i) (v i)

variable {e}

namespace Active

variable (h : e.Active T N)
    (x : e.C.Framed) (v : ∀ i, (S.profile i).SliceIdx → F.W)

include h

lemma fits_turn : e.Fits x.strings (e.turn x v).strings :=
  fun i => (h.dial i).turn_box (Tags.witt_depthOK ..) (x i) (v i)

lemma short_turn {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ e.radius) :
    f.Link e.C (e.start + s) x.strings (e.turn x v).strings ↔
      ∀ i j, ‖WittVector.constantCoeff (v i j)‖ ≤ Real.exp (-(f.speed ⟨i,j.1⟩ * s)) := by
  refine forall_congr' fun i => ?_
  have lo := f.depths_mono (show e.start ≤ e.start+s from le_add_of_nonneg_right hs)
  refine ((h.dial i).short (Tags.witt_depthOK ..) (x i) (v i)
    (f.depths_native (add_pos_of_pos_of_nonneg h.start_pos hs) i)
    (lo i) ?_).trans ?_
  · intro j
    have g := f.depths_mono hs' i ((S.profile i).outIdx j)
    rw [show e.radius = 1 * f.radius e.L by rw [one_mul]; rfl,
      f.depths_radius_scale, one_mul, ← mul_assoc] at g

    have k := g.trans (mul_le_of_le_one_left h.L_pos.le
      ((f.b_mul_small ⟨i,j⟩).le.trans (by norm_num)))
    rw [f.depths_out s ⟨i,j⟩] at k
    rw [f.depths_out _ ⟨i,j⟩, f.depths_out _ ⟨i,j⟩, mul_add]
    exact add_le_add le_rfl k
  · simp_rw [fun a j => f.depths_out a ⟨i,j⟩, mul_add, add_sub_cancel_left]

end Active
end Season
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
