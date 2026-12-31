module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Duet

/-!
# Lifted values of polynomial rows

The row for a polynomial is the indicated linear combination of shifted
projected rows; an integral combination has the analogous lifting law.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands.Word Polynomial NumberField

variable {G E K L ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Fintype ι]

variable {S : Script G E}

def Whole (p : E[X]) : Prop := ∀ i, IsIntegral ℤ (p.coeff i)

def Whole.coeff {p : E[X]} (hp : Whole p) (i : ℕ) : 𝓞 E := ⟨p.coeff i, hp i⟩

def Whole.melody {p : E[X]} (hp : Whole p) (w : ℕ → 𝓞 E) : 𝓞 E :=
  ∑ i ∈ Finset.range (p.natDegree + 1), hp.coeff i * w i

def volume (p : E[X]) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), house (p.coeff i)

theorem volume_nn (p : E[X]) : 0 ≤ volume p := Finset.sum_nonneg fun _ _ ↦ house_nonneg _

theorem Whole.bound {p : E[X]} (hp : Whole p) {m w r} (h : Short m r w)
    (le : p.natDegree ≤ m) : house (hp.melody w : E) ≤ r * volume p := by
  unfold melody volume
  push_cast
  rw [mul_comm, Finset.sum_mul]
  rw [house, map_sum]
  refine le_trans (norm_sum_le ..) (Finset.sum_le_sum fun i hi ↦ ?_)
  exact (house_mul_le ..).trans (mul_le_mul_of_nonneg_left
    (h i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans le)) (house_nonneg _))

theorem clear_two (p q : E[X]) :
    ∃ m : ℕ, 0 < m ∧ Whole (C (m : E) * p) ∧ Whole (C (m : E) * q) := by
  classical
  let s (p : E[X]) := p.support.image p.coeff
  obtain ⟨z,nz,hz⟩ := exists_integral_multiples ℤ ℚ (s p ∪ s q)
  have h (r) (hr : s r ⊆ s p ∪ s q) : Whole (C (z.natAbs : E) * r) := by
    intro i
    rw [coeff_C_mul]
    by_cases hi : r.coeff i = 0
    · rw [hi, mul_zero]
      exact isIntegral_zero
    have t := hz _ (hr (Finset.mem_image.mpr ⟨i,mem_support_iff.mpr hi,rfl⟩))
    rw [zsmul_eq_mul] at t
    rw [← Int.cast_natCast]
    rcases Int.natAbs_eq z with e | e
    · rwa [← e]
    · rw [show (z.natAbs : ℤ) = -z by omega, Int.cast_neg, neg_mul]
      exact t.neg
  exact ⟨z.natAbs, Int.natAbs_pos.mpr nz, h _ Finset.subset_union_left,
    h _ Finset.subset_union_right⟩

theorem clear_one (p : E[X]) : ∃ m : ℕ, 0 < m ∧ Whole (C (m : E) * p) := by
  obtain ⟨m,h,hp,-⟩ := clear_two p p
  exact ⟨_,h,hp⟩

namespace Voice

open ArithmeticGeometry.Langlands

variable (V : Voice S K ι)

def op (p : E[X]) : Module.End K (active V.v → K) :=
  aeval V.wind.act (p.map V.c.emb)

def song (p : E[X]) (g : G) : active V.v → K :=
  V.op p (V.wind.row g)

/-- Padded and reduced. -/
def note (p : E[X]) (t : ℕ) (g : G) : ι → Word K t :=
  pad _ (redVec t (V.song p g))

theorem op_mul (p q) : V.op (p*q) = V.op p * V.op q := by simp [op]

theorem op_C_mul (a p) : V.op (C a * p) = V.c.emb a • V.op p := by
  rw [op_mul, op, map_C, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem song_C_mul (a p g) : V.song (C a * p) g = V.c.emb a • V.song p g := by
  rw [song, op_C_mul]
  rfl

variable {V} (hv : V.Good)

theorem coeff_red {p : E[X]} (hp : Whole p) (j) {t} :
    Red ((p.map V.c.emb).coeff j) (V.c.red t (hp.coeff j)) := by
  rw [coeff_map]
  exact codec_red _ (hp.coeff j)

theorem coeff_bd {p} (hp : Whole p) (j) : ‖(p.map V.c.emb).coeff j‖ ≤ 1 :=
  (coeff_red hp j (t := 0)).norm_le

include hv

theorem Good.song_bd {p} (hp : Whole p) (g) : ‖V.song p g‖ ≤ 1 :=
  (hv.shifts.red_aeval (coeff_bd hp) g (n := 0)).norm_le

theorem Lifts.note {p} (hp : Whole p) {m t g x w} (h : V.Lifts m g x w)
    (le : p.natDegree ≤ m) :
    V.c.red t (hp.melody w) = V.note p t g ⬝ᵥ x := by
  rw [Voice.note, pad_dot, song, op, hv.shifts.eval_reply (coeff_bd hp), Whole.melody, map_sum,
    natDegree_map_eq_of_injective V.c.emb.injective]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_mul, h j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans le),
    (coeff_red hp j).eq]
  rfl

theorem Good.shift_act (d : ℕ) (g) :
    V.wind.row (S.w ^ d * g) = (V.wind.act ^ d) (V.wind.row g) := by
  rw [V.wind.pow_row, hv.wind_g]

theorem Good.norm_shift (d : ℕ) (x) : ‖(V.wind.act ^ d) x‖ ≤ ‖x‖ := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ']; exact (hv.shifts.act _).trans ih

theorem Good.norm_op {p} (hp : Whole p) (x) : ‖V.op p x‖ ≤ ‖x‖ := by
  let f := p.map V.c.emb
  change ‖aeval V.wind.act f x‖ ≤ _
  rw [f.as_sum_range_C_mul_X_pow, map_sum, LinearMap.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun j _ ↦ ?_)
  rw [map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, LinearMap.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_bd hp j)).trans (hv.norm_shift ..)

theorem Good.note_close {p} (hp : Whole p) (d : ℕ) {t g g'}
    (h : ‖V.wind.row g - V.wind.row g'‖ ≤ grain K t) :
    V.note p t (S.w^d*g) = V.note p t (S.w^d*g') := by
  apply congrArg (pad _)
  refine ((redVec_self (hv.song_bd hp _)).eq_iff
    (redVec_self (hv.song_bd hp _))).mpr ?_
  rw [song, song, hv.shift_act, hv.shift_act, ← map_sub, ← map_sub]
  exact (hv.norm_op hp _).trans ((hv.norm_shift ..).trans h)

theorem Good.note_track {p} (hp : Whole p) (hn : V.op p ≠ 0) :
    ∃ j : ℕ, ∀ t ≥ j, ∀ g, ∃ τ : Word K (t - j) → ι → Word K t,
      Function.Injective (fun a ↦ V.note p t g ⬝ᵥ τ a) := by
  obtain ⟨j,h⟩ := hv.shifts.poly_track _ hn (hv.song_bd hp)
  refine ⟨j,fun t le g ↦ ?_⟩
  obtain ⟨τ,hτ⟩ := h _ le g
  refine ⟨fun a ↦ pad _ (τ a), ?_⟩
  simp_rw [note, pad_dot, cut_pad]
  exact hτ

omit hv

theorem reduce_note {s t} (le : t ≤ s) (p g) :
    Word.reduce le ∘ V.note p s g = V.note p t g := by
  funext i; simp only [Function.comp_apply, note, pad_apply]
  split
  · exact reduce_red ..
  · exact map_zero _

theorem reduce_note_dot {s t} (le : t ≤ s) (p g x) :
    Word.reduce le (V.note p s g ⬝ᵥ x) = V.note p t g ⬝ᵥ (Word.reduce le ∘ x) := by
  rw [← reduce_note le]
  simp [dotProduct]

theorem note_nat_mul (m : ℕ) (p t g) (h : ‖V.song p g‖ ≤ 1) :
    V.note (C (m:E) * p) t g = (m : Word K t) • V.note p t g := by
  rw [note, song_C_mul, note, ← map_smul]
  exact congrArg _ ((redVec_self h).smul (by
    simpa using codec_red (t := t) V.c (m : 𝓞 E))).eq

end Voice

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
