module

public import OAI.NumberTheory.Langlands.OC.Divisor

/-!
# Separation of divisors by degree

The limit dictionary for ordinary divisors (Paper 1 Definition `amb:ordinary`).
In particular the equivalence relation is exactly weighted limiting L¹ distance
zero, and degree is strictly monotone.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

namespace Divisor

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}

lemma Rep.abs (h : Rep m d) : Rep |m| |d| := h.sup h.neg

lemma Rep.posPart (h : Rep m d) : Rep m⁺ d⁺ := h.sup Rep.zero

lemma Rep.negPart (h : Rep m d) : Rep m⁻ d⁻ := h.neg.sup Rep.zero

lemma exists_nonneg (hm : 0 ≤ m) : ∃ d, m.Rep d ∧ 0 ≤ d := by
  refine ⟨_, ?_, posPart_nonneg m.rep⟩
  simpa only [posPart_eq_self.mpr hm] using m.isRep.posPart

/-- Disjoint nonnegative divisors admit disjoint representatives. -/
lemma exists_disjoint (h : m ⊓ n = 0) :
    ∃ d e, m.Rep d ∧ n.Rep e ∧ d ⊓ e = 0 := by
  have r := m.isRep.sub n.isRep
  refine ⟨_,_,?_,?_,posPart_inf_negPart_eq_zero (m.rep - n.rep)⟩
  · have hd : (m-n)⁺ = m := by
      simpa only [posPart_def, h, sub_zero, sub_self, sup_comm] using (sub_inf m n m).symm
    simpa only [hd] using r.posPart
  · have he : (m-n)⁻ = n := by
      simpa only [negPart_def, neg_sub, h, sub_zero, sub_self] using (sub_inf m n n).symm
    simpa only [he] using r.negPart

/-! ### Degree -/

@[simp] lemma deg_zero : deg (0 : Divisor s F) = 0 := eval_zero _

@[simp] lemma deg_add (m n : Divisor s F) : (m+n).deg = m.deg + n.deg := eval_add ..

@[simp] lemma deg_neg (m : Divisor s F) : (-m).deg = -m.deg := eval_neg ..

@[simp] lemma deg_sub (m n : Divisor s F) : (m-n).deg = m.deg - n.deg := by
  simp [sub_eq_add_neg]

@[expose] def degHom : Divisor s F →+ ℝ where
  toFun := deg
  map_zero' := deg_zero
  map_add' := deg_add

@[simp] lemma deg_sum {ι : Type*} (t : Finset ι) (f : ι → Divisor s F) :
    (∑ i ∈ t, f i).deg = ∑ i ∈ t, (f i).deg := map_sum degHom _ _

lemma Rep.deg (hm : Rep m d) : Tendsto (fun i ↦ total (d i)) s.U (𝓝 m.deg) := by
  simpa only [Divisor.deg, Set.indicator_univ] using hm.tendsto (fun _ ↦ Set.univ)

lemma deg_mono : Monotone (deg (s := s) (F := F)) := fun _ _ h ↦ h _

lemma deg_split (m : Divisor s F) (A) :
    m.deg = m.eval A + m.eval (fun i ↦ (A i)ᶜ) := by
  simpa only [deg,Set.univ_inter,Set.compl_eq_univ_sdiff] using m.eval_split (fun _ ↦ Set.univ) A

lemma eq_of_deg_le (h : m ≤ n) (hd : n.deg ≤ m.deg) : m = n := by
  apply le_antisymm h
  intro A
  rw [deg_split n A, deg_split m A] at hd
  exact le_of_add_le_add_right ((add_le_add le_rfl (h _)).trans hd)

lemma deg_strictMono : StrictMono (deg (s := s) (F := F)) :=
  fun _ _ h ↦ lt_of_not_ge (fun h' ↦ h.ne (eq_of_deg_le h.le h'))

@[simp] lemma deg_abs_eq_zero : |m|.deg = 0 ↔ m = 0 := by
  constructor
  · intro h
    have hz := (eq_of_deg_le (abs_nonneg m) (by rw [h,deg_zero])).symm
    exact le_antisymm ((le_abs_self m).trans_eq hz)
      (neg_nonpos.mp ((neg_le_abs m).trans_eq hz))
  · rintro rfl
    simp

lemma Rep.eq_zero (hm : Rep m d) :
    m = 0 ↔ Tendsto (fun i ↦ total |d i|) s.U (𝓝 0) := by
  rw [← deg_abs_eq_zero]
  exact ⟨fun h ↦ h ▸ hm.abs.deg, tendsto_nhds_unique hm.abs.deg⟩

lemma Rep.eq (hm : Rep m d) (hn : Rep n e) :
    m = n ↔ Tendsto (fun i ↦ total |d i - e i|) s.U (𝓝 0) :=
  sub_eq_zero.symm.trans (hm.sub hn).eq_zero

lemma Rep.le_iff (hm : Rep m d) (hn : Rep n e) :
    m ≤ n ↔ Tendsto (fun i ↦ total (d i - e i)⁺) s.U (𝓝 0) := by
  rw [← sub_nonpos, ← posPart_eq_zero, ← deg_abs_eq_zero,
    abs_of_nonneg (posPart_nonneg (m-n))]
  exact ⟨fun h ↦ h ▸ (hm.sub hn).posPart.deg, tendsto_nhds_unique (hm.sub hn).posPart.deg⟩

lemma valid_of_tendsto {a : ℝ} (h : ∀ᶠ i in s.U, Raster (s.K i) (d i))
    (h' : Tendsto (fun i ↦ total |d i|) s.U (𝓝 a)) : Valid d :=
  ⟨h, a+1, h'.eventually (ge_mem_nhds (lt_add_one _))⟩

lemma rep_zero (h : ∀ᶠ i in s.U, Raster (s.K i) (d i))
    (h' : Tendsto (fun i ↦ total |d i|) s.U (𝓝 0)) : Rep 0 d :=
  let r := (valid_of_tendsto h h').isRep
  (r.eq_zero.mpr h') ▸ r

/-! ### Coefficients -/

variable (v : Place F)

@[simp] lemma coeff_zero : (0 : Divisor s F).coeff v = 0 := by
  simp [coeff,eval_zero]

@[simp] lemma coeff_add (m n : Divisor s F) : (m+n).coeff v = m.coeff v + n.coeff v := by
  simp [coeff,eval_add,add_div]

@[simp] lemma coeff_neg (m : Divisor s F) : (-m).coeff v = -m.coeff v := by
  simp [coeff, eval_neg, neg_div]

@[simp] lemma coeff_sub (m n : Divisor s F) : (m-n).coeff v = m.coeff v - n.coeff v := by
  simp [sub_eq_add_neg]

@[expose] def coeffHom : Divisor s F →+ ℝ where
  toFun m := m.coeff v
  map_zero' := coeff_zero _
  map_add' := coeff_add _

@[simp] lemma coeff_sum {ι : Type*} (t : Finset ι) (f : ι → Divisor s F) :
    (∑ i ∈ t, f i).coeff v = ∑ i ∈ t, (f i).coeff v := map_sum (coeffHom v) _ _

lemma coeff_mono : Monotone (fun m : Divisor s F ↦ m.coeff v) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (h _) v.weight_pos.le

lemma coeff_nonneg (hm : 0 ≤ m) : 0 ≤ m.coeff v :=
  (coeff_zero v).symm.trans_le (coeff_mono v hm)

lemma total_at {a : Point F} (ha : ∀ w ≠ v, a w = 0) :
    total a = v.weight * a v :=
  tsum_eq_single v (fun w h ↦ by rw [ha _ h,mul_zero])

lemma Rep.coeff (hm : Rep m d) : Tendsto (fun i ↦ d i v) s.U (𝓝 (m.coeff v)) := by
  apply ((hm.tendsto _).div_const _).congr
  intro i
  rw [total_at v, Set.indicator_of_mem (Set.mem_singleton v),
    mul_div_cancel_left₀ _ v.weight_pos.ne']
  exact fun w h ↦ Set.indicator_of_notMem (show w ∉ ({v} : Set _) from h) _

@[simp] lemma coeff_sup (m n : Divisor s F) :
    (m ⊔ n).coeff v = m.coeff v ⊔ n.coeff v :=
  tendsto_nhds_unique ((m.isRep.sup n.isRep).coeff v) ((m.isRep.coeff v).max (n.isRep.coeff v))

@[simp] lemma coeff_inf (m n : Divisor s F) :
    (m ⊓ n).coeff v = m.coeff v ⊓ n.coeff v :=
  tendsto_nhds_unique ((m.isRep.inf n.isRep).coeff v) ((m.isRep.coeff v).min (n.isRep.coeff v))

end Divisor

end OAI.NumberTheory.Langlands.OC
