module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mood
public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Upper

/-!
# Rank-one double coset criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace ADLV

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} [Fact p.Prime] {k : Type} [Field k] [PerfectRing k p] [ZeroCast k p]

namespace Eliminate

lemma isolate (i j : Fin n) (g : GroupMat n p k) :
    ∃ h, Bound 0 (g⁻¹*h) ∧ ∀ l, l ≠ j → h.val i l = 0 := by
  have aux (s : Finset (Fin n)) : ∃ h, Bound 0 (g⁻¹*h) ∧ ∀ l ∈ s, l ≠ i → h.val i l = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨g, by rw [inv_mul_cancel]; exact Bound.one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨h,b,c⟩ := ih
      rcases eq_or_ne i a with rfl|ia
      · exact ⟨h,b,fun _ hl ne => c _ ((Finset.mem_insert.mp hl).resolve_left ne) ne⟩
      obtain ⟨z,m,e⟩ := clear ia h
      refine ⟨z, pass b m.bound, fun l hl ne => ?_⟩
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact e
      rw [m.fixed _ _ ne (ne_of_mem_of_not_mem hl ha),c _ hl ne]
  obtain ⟨h,b,c⟩ := aux Finset.univ
  simp only [Finset.mem_univ,forall_const] at c
  rcases eq_or_ne i j with rfl|ij
  · exact ⟨_,b,c⟩
  refine ⟨h * spin ij 1, ?_, ?_⟩
  · rw [← mul_assoc]
    exact b.mul (bound_spin ij Laurent.one_fil)
  · intro l lj
    rcases eq_or_ne l i with rfl|li
    · simp [spin_columns,c _ ij.symm]
    rw [Units.val_mul,spin_columns,ite_eq_right li,ite_eq_right lj,c _ li]

end Eliminate

variable [NeZero n]

def oneSpot (n : ℕ) [NeZero n] (w : ℤ) : Vec n :=
  fun i => if i=0 then w else 0

lemma total_oneSpot (w : ℤ) : total (oneSpot n w) = w := by simp [total,oneSpot]

/-- Strip off one factor of degree 1 if inverse nonintegral. -/
private lemma strip {g : GroupMat n p k}
    (hs : Size 0 g.val) (hf : ¬ Bound 0 g) :
    ∃ a b, Bound 0 a ∧ Size 0 b.val ∧ degree g = degree b + 1 ∧
      g = a * diag p k (oneSpot n 1) * b := by
  have hn : ¬ Size 0 (g⁻¹).val := fun h => hf ⟨hs,h⟩
  simp only [Size,neg_zero, not_forall] at hn
  obtain ⟨i,j,hn⟩ := hn
  obtain ⟨h,hb,hz⟩ := Eliminate.isolate i 0 (g⁻¹)
  rw [inv_inv] at hb
  have M (v : GroupMat n p k) (l) :
      (h*v).val i l = h.val i 0 * v.val 0 l := by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single 0]
    · exact fun _ _ h => by rw [hz _ h,zero_mul]
    · simp
  have hy : ¬ (h.val i 0).Fil 0 := by
    intro hf
    apply hn
    rw [show g⁻¹ = h*(g*h)⁻¹ by simp, M]
    exact hf.mul (hb.2 _ _)

  rw [← Laurent.le_ord_iff, not_le] at hy
  have high (l) : ((h⁻¹).val 0 l).Fil 1 := by
    rw [← Laurent.le_ord_iff]
    by_contra! hl
    have e : ((1 : GroupMat n p k).val i l).Fil 0 := Bound.one.1 i l
    rw [← mul_inv_cancel h,M,← Laurent.le_ord_iff,Laurent.ord_mul] at e
    obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hy)
    obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl)
    rw [← ha, WithTop.coe_lt_coe] at hy
    rw [← hb, WithTop.coe_lt_coe] at hl
    rw [← ha, ← hb, ← WithTop.coe_add, WithTop.coe_le_coe] at e
    omega
  have bound : Size 0 (h⁻¹).val := by
    rw [show h⁻¹ = (g*h)⁻¹*g by simp]
    exact hb.2.mul hs
  let d := diag p k (oneSpot n 1)
  have e : g*h*d*(d⁻¹*h⁻¹) = g := by simp [mul_assoc]
  refine ⟨_,_,hb,?_,?_,e.symm⟩
  · intro i j
    unfold d
    rw [Units.val_mul,← diag_neg,diag_val,Matrix.diagonal_mul,Laurent.fil_pz_mul]
    rcases eq_or_ne i 0 with rfl|hi
    · simpa [oneSpot] using high j
    simpa [oneSpot,hi] using bound i j
  · conv_lhs => rw [← e]
    rw [degree_mul,degree_mul,hb.degree_eq_zero, degree_diag,total_oneSpot]
    omega

lemma integral_inv {g : GroupMat n p k} (hs : Size 0 g.val) (hz : degree g = 0) :
    Bound 0 g := by
  by_contra hf
  obtain ⟨_,_,_,hb,e,_⟩ := strip hs hf
  linarith [hb.degree_nonneg]

namespace Step
variable {g h : GroupMat n p k} {w : ℤ}

omit [NeZero n] in
lemma zero : Step 0 g h ↔ Bound 0 (g⁻¹*h) := by
  refine ⟨fun s => ⟨s.forward le_rfl,?_⟩,fun s => ⟨fun _ => s.1,fun _ => ?_,?_⟩⟩
  · simpa using s.backward le_rfl
  · simpa using s.2
  · have := s.degree_eq_zero
    rw [degree_mul,degree_inv] at this
    omega

private lemma factor_one (s : Step 1 g h) :
    ∃ a b, Bound 0 a ∧ Bound 0 b ∧
      g⁻¹*h = a * diag p k (oneSpot n 1) * b := by
  have e : degree (g⁻¹*h) = 1 := by
    rw [degree_mul,degree_inv]
    linarith [s.degree_diff]
  obtain ⟨_,_,ha,hb,d,f⟩ := strip (s.forward (by decide)) (fun h => by
    rw [h.degree_eq_zero] at e; contradiction)
  exact ⟨_,_,ha,integral_inv hb (by omega),f⟩

lemma factor (hw : |w| ≤ 1) (s : Step w g h) :
    ∃ a b, Bound 0 a ∧ Bound 0 b ∧
      g⁻¹*h = a * diag p k (oneSpot n w) * b := by
  rw [abs_le] at hw

  rcases show w = 0 ∨ w = 1 ∨ w = -1 by omega with rfl|rfl|rfl
  · have : oneSpot n 0 = 0 := funext fun _ => by simp [oneSpot]
    exact ⟨_,_,Bound.one, zero.mp s,by simp [this]⟩
  · exact s.factor_one
  · have s' : Step 1 h g :=
      ⟨fun _ => s.backward (by decide), by simp,by linarith [s.degree_diff]⟩
    obtain ⟨_,_,ha,hb,e⟩ := s'.factor_one
    have d : oneSpot n (-1) = -(oneSpot n 1) := by funext i; by_cases h : i = 0 <;> simp [oneSpot,h]
    refine ⟨_,_,hb.inv,ha.inv,?_⟩
    rw [show g⁻¹*h = (h⁻¹*g)⁻¹ by simp,e,d,diag_neg]
    simp [mul_assoc]

lemma iff_bound (hw : |w| ≤ 1) :
    Step w g h ↔ ∃ a, Bound 0 a ∧ Bound 0 ((g * a * diag p k (oneSpot n w))⁻¹ * h) := by
  constructor
  · intro s
    obtain ⟨a,b,ha,hb,e⟩ := s.factor hw
    refine ⟨a,ha,?_⟩
    rw [mul_inv_rev,mul_inv_rev,mul_assoc,mul_assoc,e]
    simpa [mul_assoc]
  · rintro ⟨a,ha,hb⟩
    have s : Step w 1 (diag p k (oneSpot n w)) := by
      rw [← diag_zero, step_diag]
      exact ⟨fun _ i => by simp [oneSpot]; aesop,
        fun _ i => by simp [oneSpot]; aesop, by rw [total_oneSpot]; simp [total]⟩
    exact (s.left (g*a)).right (by simpa using ha.inv) hb

end Step
end ADLV

open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} [Fact p.Prime] {E : Type}
    {k : Type} [Field k] [PerfectRing k p] [ZeroCast k p]
    {g h : Gauge n E (Laurent p k)}

lemma Coset.mk_eq_iff :
    mk (WittVector p k) g = mk _ h ↔ ∀ e, ADLV.Bound 0 ((g e)⁻¹ * h e) := by
  change _ ↔ ∀ e, ADLV.Bound 0 ((g⁻¹ * h) e)
  rw [mk_eq_mk, ← ADLV.bound_iff,Gauge.bounded_zero_iff]
  exact exists_congr fun _ => eq_inv_mul_iff_mul_eq.symm

namespace Step

variable (s : Step n E)

open Classical in
def beat (e : E) : ℤ :=
  if e = s.factor then if s.down then 1 else -1 else 0

lemma beat_le (e) : |s.beat e| ≤ 1 := by
  unfold beat
  split_ifs <;> decide

variable [NeZero n]

lemma diag_pu (h : s.rank = 1) (e : E) :
    s.diag (Laurent.pu p k) e = ADLV.diag p k (ADLV.oneSpot n (s.beat e)) := by
  classical
  apply Units.ext
  change Gauge.matrix _ _ = _
  rw [matrix_diag, h, ADLV.diag_val]
  congr 1
  funext i
  simp only [ADLV.oneSpot, beat, show i.val < 1 ↔ i = 0 by rw [Fin.ext_iff,Fin.val_zero]; omega]
  by_cases e' : e = s.factor <;> by_cases i' : i = 0 <;> cases d : s.down <;>
    simp [e',i',Laurent.pz]

lemma modifies_pu (hs : s.rank = 1) :
    s.Modifies (Laurent.pu p k) (Coset.mk (WittVector p k) g) (Coset.mk _ h) ↔
      ∀ e, ADLV.Step (s.beat e) (g e) (h e) := by
  simp only [modifies_mk,Coset.mk_eq_iff]
  have hh (e) : ADLV.Step (s.beat e) (g e) (h e) ↔
      ∃ a, ADLV.Bound 0 a ∧ ADLV.Bound 0 ((g e * a * s.diag (Laurent.pu p k) e)⁻¹ * h e) := by
    rw [ADLV.Step.iff_bound (s.beat_le e), s.diag_pu hs]
  constructor
  · rintro ⟨a,ha⟩ e
    exact (hh e).mpr
      ⟨_,(ADLV.bound_iff ..).mp (Gauge.bounded_laurent a) e,ha e⟩
  · intro h
    choose a ha hb using fun e => (hh e).mp (h e)
    obtain ⟨u,hu⟩ := Gauge.bounded_zero_iff.mp ((ADLV.bound_iff ..).mpr ha)
    rw [← hu] at hb
    exact ⟨_,hb⟩
