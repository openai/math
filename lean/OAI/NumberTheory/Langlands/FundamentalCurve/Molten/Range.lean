module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Contact
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-! Contact parameters. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open Langlands

open Langlands.ArithmeticIntersections

variable {L : ℝ} {p : Nat.Primes}
variable {j : ℤ} {A B C : Box L} {w d : ℝ} (r : Range p j A B C w d)

namespace Range

include r

theorem sub : A ≤ C :=
  ⟨r.band.symm.le, (le_add_of_nonneg_right B.pos.le).trans r.thick⟩

theorem move : B.band = A.band.shift (j * logPrime p) :=
  r.cross.band.trans (by rw [r.band])

theorem broadLeft : A.age * logPrime p < w :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right r.sub.2 (logPrime_pos p).le) r.broad

theorem broadRight : B.age * logPrime p < w :=
  (mul_lt_mul_of_pos_right r.cross.age (logPrime_pos p)).trans r.broad

theorem width : 0 < w :=
  (mul_pos C.pos (logPrime_pos p)).trans r.broad

theorem duration : 0 < d :=
  (mul_pos (mul_pos (add_pos A.pos B.pos) (logPrime_pos p)) A.band.upper_pos).trans_le r.long

theorem room (h : L < logPrime p) : A.mass + B.mass < w := by
  unfold Box.mass
  rw [r.move, FBand.shift_len, ← add_mul]
  exact lt_of_le_of_lt (mul_le_mul r.thick (A.band.len_le.trans h.le)
    A.band.len_pos.le C.pos.le) r.broad

theorem separated (h : L < logPrime p) : A.band.hi < B.band.lo := by
  rw [r.move, FBand.shift_lo]
  have hj : 1 ≤ (j : ℝ) := by exact_mod_cast (Int.add_one_le_of_lt r.forward)
  linarith [A.band.short, mul_le_mul_of_nonneg_right hj (logPrime_pos p).le]

theorem cross_of {a b} (hab : b - a = d) : Cross p j C B a b :=
  ⟨r.cross.band,r.cross.age,by linarith [r.duration],by simpa [hab] using r.cross.bound⟩

theorem wider {v} (h : w ≤ v) : Range p j A B C v d :=
  { r with broad := r.broad.trans_le h }

open Filter in
theorem longer {d'} (h : d ≤ d') : ∀ᶠ v in atTop, ∃ D, Range p j A B D v d' := by
  have hd := r.duration.trans_le h
  have hK := mul_pos (logPrime_pos p) (lt_min C.band.lower_pos B.band.lower_pos)
  let D : Box L := ⟨C.band,_,add_pos C.pos (div_pos hd hK)⟩
  have ha : C.age < D.age := lt_add_of_pos_right _ (div_pos hd hK)
  filter_upwards [eventually_gt_atTop (D.age * logPrime p)] with v hv
  refine ⟨D,r.forward,r.band,r.thick.trans ha.le,r.long.trans h,
    ⟨r.cross.band,r.cross.age.trans ha,neg_nonpos.mpr hd.le,?_⟩,hv⟩
  rw [crossDepth, mul_assoc, zero_sub, neg_neg]
  apply (div_le_iff₀ hK).mp
  exact le_sub_iff_add_le'.mpr (add_le_add_left r.cross.age.le _)

omit r

/-- In particular the manuscript parameters suffice. -/
theorem make (hj : 0 < j) (hband : B.band = A.band.shift (j * logPrime p))
    (same : C.band = A.band)
    (m : B.age + (A.age + B.age) * Real.exp A.band.len ≤ C.age)
    (hw : C.age * logPrime p < w) :
    Range p j A B C w ((A.age + B.age) * logPrime p * A.band.upper) := by
  have hab := add_pos A.pos B.pos
  have ab := mul_le_mul_of_nonneg_left (Real.one_le_exp A.band.len_pos.le) hab.le
  have hlog := logPrime_pos p
  have hd := mul_pos (mul_pos hab hlog) A.band.upper_pos
  refine ⟨hj,same,by linarith [B.pos],le_rfl,
    ⟨same.symm ▸ hband,by linarith,by linarith,?_⟩,hw⟩
  have lo : A.band.lower ≤ B.band.lower := by
    rw [hband]
    apply Real.exp_le_exp.mpr
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hj.le) hlog.le)
  have up : A.band.upper = Real.exp A.band.len * A.band.lower := by
    rw [FBand.upper, FBand.lower, ← Real.exp_add, FBand.len, sub_add_cancel]
  rw [zero_sub, neg_neg, crossDepth, same, min_eq_left lo, up,
    show (A.age + B.age) * logPrime p * (Real.exp A.band.len * A.band.lower) =
      ((A.age + B.age) * Real.exp A.band.len) * logPrime p * A.band.lower by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_sub_iff_add_le'.mpr m) hlog.le) A.band.lower_pos.le

theorem exists_common (hj : 0 < j) (hband : B.band = A.band.shift (j * logPrime p)) :
    ∃ C w d, Range p j A B C w d := by
  let C : Box L := ⟨A.band, _, add_pos B.pos (mul_pos (add_pos A.pos B.pos)
    (Real.exp_pos A.band.len))⟩
  exact ⟨C, _, _, make hj hband rfl le_rfl (lt_add_one _)⟩

end Range

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [CompactSpace G]

theorem time_closed {f : Profile G} (hf : f ≤ A.profile) {z} (hz : z ∈ tsupport f) :
    z.1.toAdd ∈ Set.Icc A.band.lo A.band.hi := by
  refine closure_minimal ?_ (isClosed_Icc.preimage continuous_fst.toAdd) hz
  intro y hy
  have pos : 0 < A.profile y := (lt_of_le_of_ne (f.nonneg y) (Ne.symm hy)).trans_le (hf y)
  rw [Box.profile_apply] at pos
  split at pos
  · exact Set.Ioc_subset_Icc_self ‹_›
  · exact (lt_irrefl 0 pos).elim

theorem disjoint {f g : Profile G} (hf : f ≤ A.profile) (hg : g ≤ B.profile)
    (h : A.band.hi < B.band.lo) : Disjoint (tsupport f) (tsupport g) :=
  Set.disjoint_left.mpr fun _ hx hy => h.not_ge ((time_closed hg hy).1.trans (time_closed hf hx).2)

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
