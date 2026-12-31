module

public import OAI.NumberTheory.Langlands.OC.Mat.Budget
public import OAI.NumberTheory.Langlands.OC.TameBasic
public import OAI.NumberTheory.Langlands.OC.Divisor.DivisorSingle

/-!
# Basic matrix budget estimates

Algebra and fixed-place local-to-global criterion. No product formula here.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

namespace Mat

open Divisor

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}
variable {X Y Z W : Space s} {M M' : Mat X Y F}


/-! ### Raw packages -/

abbrev atPlace (M : Mat X Y F) (v : Place F) : Mat X Y v.Comp :=
  M.map (algebraMap F v.Comp)

lemma norm_atPlace (M : Mat X Y F) (v : Place F) (i y x) :
    ‖M.atPlace v i y x‖ = v.abv (M i y x) := v.norm_algebraMap _

lemma _root_.OAI.NumberTheory.Langlands.OC.Scale.cast_K_pos (s : Scale) (i) : 0 < (s.K i : ℝ) := by exact_mod_cast s.K_pos i

private lemma grow {a b : ℝ} {i : s.ι} (h : a ≤ b) :
    Real.exp (a * s.K i) ≤ Real.exp (b * s.K i) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma Fits.mono (h : M.Fits d) (h' : ∀ᶠ i in s.U, d i ≤ e i) : M.Fits e :=
  (h.and h').mono fun _ hi v y x ↦ (hi.1 v y x).trans (grow (hi.2 v))

lemma Fits.congr (h : M.Fits d) (h' : ∀ᶠ i in s.U, M i = M' i) : M'.Fits d :=
  (h.and h').mono fun _ hi ↦ hi.2 ▸ hi.1

lemma Budget.mono (h : M.Budget m) (h' : m ≤ n) : M.Budget n := by
  obtain ⟨g,d,hd,hd'⟩ := h
  have r := hd.sup n.isRep
  rw [sup_of_le_right h'] at r
  exact ⟨g,_,r,hd'.mono (.of_forall fun _ ↦ le_sup_left)⟩

lemma Budget.congr (h : M.Budget m) (h' : ∀ᶠ i in s.U, M i = M' i) : M'.Budget m := by
  obtain ⟨g,d,hd,hd'⟩ := h
  exact ⟨g,d,hd,hd'.congr h'⟩

lemma Budget.inf (h : M.Budget m) (h' : M.Budget n) : M.Budget (m ⊓ n) := by
  obtain ⟨g,d,hd,hd'⟩ := h
  obtain ⟨-,e,he,he'⟩ := h'
  refine ⟨g,_,hd.inf he,?_⟩
  filter_upwards [hd',he'] with i h h' v y x
  rw [Pi.inf_apply,Pi.inf_apply]
  rcases min_choice (d i v) (e i v) with q | q <;> rw [q]
  · exact h v y x
  · exact h' v y x

lemma Budget.atMost (h : M.Budget m) (v : Place F) : (M.atPlace v).AtMost (m.coeff v) := by
  intro r hr
  obtain ⟨-,d,hd,hd'⟩ := h
  filter_upwards [hd', (hd.coeff v).eventually (ge_mem_nhds hr)] with i hi hir y x
  rw [norm_atPlace]
  exact (hi v y x).trans (grow hir)

lemma Admissible.tame (h : M.Admissible) (v : Place F) : (M.atPlace v).Tame := by
  obtain ⟨m,hm⟩ := h
  exact ⟨hm.grade,_,hm.atMost v⟩

/-! ### Size -/

lemma entry_le_size (M : Mat X Y F) (i) (v : Place F) (y x) : v.abv (M i y x) ≤ M.size i v :=
  le_csSup ((Set.finite_range _).insert _).bddAbove (.inr ⟨(y,x),rfl⟩)

lemma size_nonneg (M : Mat X Y F) (i v) : 0 ≤ M.size i v :=
  le_csSup ((Set.finite_range _).insert _).bddAbove (.inl rfl)

lemma size_le {i} {v : Place F} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ y x, v.abv (M i y x) ≤ a) : M.size i v ≤ a := by
  apply csSup_le ⟨0,.inl rfl⟩
  rintro _ (rfl|⟨⟨y,x⟩,rfl⟩)
  · exact ha
  · exact h y x

lemma size_eq_zero {i} {v : Place F} : M.size i v = 0 ↔ M i = 0 := by
  constructor
  · intro h
    ext y x
    exact (map_eq_zero _).mp <|
      le_antisymm ((M.entry_le_size i v y x).trans_eq h) (v.abv.nonneg _)
  · intro h
    exact le_antisymm (size_le le_rfl (by simp [h])) (size_nonneg ..)

lemma size_pos {i} (h : M i ≠ 0) (v) : 0 < M.size i v :=
  (size_nonneg ..).lt_of_ne (Ne.symm (size_eq_zero.not.mpr h))

lemma size_attained {i} (h : M i ≠ 0) (v : Place F) :
    ∃ y x, v.abv (M i y x) = M.size i v := by
  have q : M.size i v ∈ insert 0 (Set.range fun t : Y.basis i × X.basis i ↦
      v.abv (M i t.1 t.2)) :=
    Set.Nonempty.csSup_mem ⟨_,.inl rfl⟩ ((Set.finite_range _).insert _)
  rcases q with q|⟨⟨y,x⟩,e⟩
  · exact ((size_pos h v).ne' q).elim
  · exact ⟨y,x,e⟩

lemma exp_logSize {i} (h : M i ≠ 0) (v) :
    Real.exp (M.logSize i v * s.K i) = M.size i v := by
  rw [logSize, div_mul_cancel₀ _ (s.cast_K_pos i).ne', Real.exp_log (size_pos h v)]

lemma logSize_le {i} (h : M i ≠ 0) (v : Place F) (a : ℝ) :
    M.logSize i v ≤ a ↔ ∀ y x, v.abv (M i y x) ≤ Real.exp (a * s.K i) := by
  rw [← mul_le_mul_iff_left₀ (s.cast_K_pos i), ← Real.exp_le_exp, exp_logSize h]
  exact ⟨fun h' y x ↦ (entry_le_size ..).trans h', size_le (Real.exp_pos _).le⟩

lemma entry_le_logSize (M : Mat X Y F) (i) (v : Place F) (y x) :
    v.abv (M i y x) ≤ Real.exp (M.logSize i v * s.K i) := by
  by_cases h : M i = 0
  · simp [h,(Real.exp_pos _).le]
  · exact (logSize_le h v _).mp le_rfl y x

lemma fits_logSize (M : Mat X Y F) : M.Fits M.logSize :=
  .of_forall (entry_le_logSize M)

/-! ### Fixed-place local-to-global -/

open Classical in
private def cap (M : Mat X Y F) (i) (v) (c : ℝ) :=
  if M i = 0 then c else max c (M.logSize i v)

private lemma tendsto_cap {v : Place F} {c : ℝ} (h : (M.atPlace v).AtMost c) :
    Tendsto (fun i ↦ cap M i v c) s.U (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · exact fun r hr ↦ .of_forall fun i ↦ by
      unfold cap
      split
      · exact hr
      · exact hr.trans_le (le_max_left ..)
  · intro r hr
    obtain ⟨a,ha,har⟩ := exists_between hr
    filter_upwards [h a ha] with i hi
    unfold cap
    split
    · exact hr
    · rename_i hn
      have q := (logSize_le hn v a).mpr (by simpa only [norm_atPlace] using hi)
      exact (max_le ha.le q).trans_lt har

private lemma cap_bound (M : Mat X Y F) (i) (v : Place F) (y x c) :
    v.abv (M i y x) ≤ Real.exp (cap M i v c * s.K i) := by
  unfold cap
  split
  · rename_i h
    simp [h,(Real.exp_pos _).le]
  · exact (entry_le_logSize ..).trans (grow (le_max_right ..))

lemma budget_of_finite (g : X.grade = Y.grade) (S : Finset (Place F)) (hd : Rep m d)
    (hs : ∀ v ∈ S, (M.atPlace v).AtMost (m.coeff v))
    (hf : ∀ᶠ i in s.U, ∀ (v : Place F), v ∉ S → ∀ y x,
      v.abv (M i y x) ≤ Real.exp (d i v * s.K i)) :
    M.Budget m := by
  classical
  let e : Raw s F := fun i v ↦ if v ∈ S then ceil v (s.K i) (cap M i v (m.coeff v)) else d i v
  have q : ∀ i v, v ∉ S → e i v = d i v := fun _ _ h ↦ ite_eq_right h
  have r : Rep m e := by
    refine hd.finite S ?_ (.of_forall q) ?_
    · filter_upwards [hd.valid.raster] with i h
      refine h.finite_edit S (q i) fun v hv ↦ ?_
      simpa only [e, ite_eq_left hv] using ceil_value v (s.K_pos i) (cap M i _ (m.coeff v))
    · intro v hv
      simpa only [e, ite_eq_left hv] using tendsto_ceil v (tendsto_cap (hs v hv))
  refine ⟨g,e,r,hf.mono fun i hi v y x ↦ ?_⟩
  dsimp only [e]
  split
  · exact (cap_bound ..).trans (grow (le_ceil _ (s.K_pos i) _))
  · exact hi v (by assumption) y x

/-- Fixed finite exceptional set, arbitrary upper bounds there. -/
lemma budget_sum_single (g : X.grade = Y.grade)
    (S : Finset (Place F)) (a : Place F → ℝ)
    (hs : ∀ v ∈ S, (M.atPlace v).AtMost (a v))
    (hf : ∀ᶠ i in s.U, ∀ (v : Place F), v ∉ S → ∀ y x, v.abv (M i y x) ≤ 1) :
    M.Budget (∑ v ∈ S, single s v (a v)) := by
  obtain ⟨d,r,hd⟩ := sum_single_rep s S a
  refine budget_of_finite g S r ?_ ?_
  · intro v hv
    rw [coeff_sum_single s v S a hv]
    exact hs v hv
  · filter_upwards [hf] with i hi v hv y x
    simpa [hd i v hv] using hi v hv y x

lemma budget_of_arch (g : X.grade = Y.grade) (hd : Rep m d)
    (hs : ∀ v : NumberField.InfinitePlace F, (M.atPlace v).AtMost (m.coeff v))
    (hf : ∀ᶠ i in s.U, ∀ (v : FinPlace F) y x,
      v.toPlace.abv (M i y x) ≤ Real.exp (d i v * s.K i)) :
    M.Budget m := by
  classical
  apply budget_of_finite g (Finset.univ.image Place.infinite) hd
  · intro v hv
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.mp hv
    exact hs w
  · filter_upwards [hf] with i hi v hv
    cases v with
    | finite w => exact hi w
    | infinite w => exact (hv (by simp)).elim

/-! ### Algebra -/

lemma budget_zero (g : X.grade = Y.grade) (m : Divisor s F) :
    (0 : Mat X Y F).Budget m :=
  ⟨g,_,m.isRep,.of_forall fun i v y x ↦ by simp [(Real.exp_pos _).le]⟩

lemma budget_of_01 (g : X.grade = Y.grade)
    (h : ∀ᶠ i in s.U, ∀ y x, M i y x = 0 ∨ M i y x = 1) : M.Budget 0 := by
  refine ⟨g,_,Rep.zero,h.mono fun i hi v y x ↦ ?_⟩
  rcases hi y x with h|h <;> simp [h]

lemma budget_ofFn (g : X.grade = Y.grade) (f : ∀ i, X.basis i → Y.basis i) :
    (ofFn f : Mat X Y F).Budget 0 := by
  refine budget_of_01 g (.of_forall fun i y x ↦ ?_)
  rw [ofFn_apply]; split <;> simp

lemma Budget.neg (h : M.Budget m) : (-M).Budget m := by
  obtain ⟨g,d,hd,hd'⟩ := h
  exact ⟨g,d,hd,Eventually.mono hd' fun i hi v y x ↦ by
    simpa only [Pi.neg_apply,Matrix.neg_apply,AbsoluteValue.map_neg] using hi v y x⟩

lemma Budget.transpose (h : M.Budget m) : M.transpose.Budget m := by
  obtain ⟨g,d,hd,hd'⟩ := h
  exact ⟨g.symm,d,hd,Eventually.mono hd' fun _ hi v x y ↦ hi v y x⟩

lemma Budget.add (h : M.Budget m) (h' : M'.Budget m) : (M+M').Budget m := by
  obtain ⟨d,rd,hd⟩ := h.witness
  obtain ⟨e,re,he⟩ := h'.witness
  have r := rd.sup re
  rw [sup_idem] at r
  refine budget_of_arch h.grade r ?_ ?_
  · intro v
    have q : (M + M').atPlace v = M.atPlace v + M'.atPlace v :=
      funext fun i ↦ Matrix.map_add _ (map_add _) _ _
    rw [q]
    exact (h.atMost _).add (h'.atMost _)
  · filter_upwards [hd,he] with i hi hi' v y x
    exact (v.isNonarchimedean _ _).trans (max_le
      ((hi v y x).trans (grow (le_max_left ..)))
      ((hi' v y x).trans (grow (le_max_right ..))))

lemma Budget.add_sup (h : M.Budget m) (h' : M'.Budget n) : (M+M').Budget (m ⊔ n) :=
  (h.mono le_sup_left).add (h'.mono le_sup_right)

lemma Budget.sub (h : M.Budget m) (h' : M'.Budget m) : (M-M').Budget m := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

private lemma product {v : Place F} {a b : F} {x y : ℝ} {i : s.ι}
    (ha : v.abv a ≤ Real.exp (x * s.K i))
    (hb : v.abv b ≤ Real.exp (y * s.K i)) :
    v.abv (a*b) ≤ Real.exp ((x+y) * s.K i) := by
  rw [map_mul,add_mul,Real.exp_add]
  exact mul_le_mul ha hb (v.abv.nonneg _) (Real.exp_pos _).le

lemma Budget.tensor {N : Mat Z W F} (h : M.Budget m) (h' : N.Budget n) :
    (M.tensor N).Budget (m+n) := by
  obtain ⟨g,d,rd,hd⟩ := h
  obtain ⟨g',e,re,he⟩ := h'
  refine ⟨congrArg₂ (· + ·) g g', _, rd.add re, ?_⟩
  filter_upwards [hd,he] with i hi hi' v y x
  exact product (hi v y.1 x.1) (hi' v y.2 x.2)

lemma Budget.seq {N : Mat Y Z F} (h : M.Budget m) (h' : N.Budget n) :
    (M.seq N).Budget (m+n) := by
  obtain ⟨d,rd,hd⟩ := h.witness
  obtain ⟨e,re,he⟩ := h'.witness
  refine budget_of_arch (h.grade.trans h'.grade) (rd.add re) ?_ ?_
  · intro v
    have q : (M.seq N).atPlace v = (M.atPlace v).seq (N.atPlace v) :=
      funext fun _ ↦ Matrix.map_mul
    rw [q,coeff_add]
    exact (h.atMost _).seq (h'.atMost _)
  · filter_upwards [hd,he] with i hi hi' v z x
    rw [seq_apply,Matrix.mul_apply]
    rcases (Finset.univ (α := Y.basis i)).eq_empty_or_nonempty with q|q
    · simp [q,(Real.exp_pos _).le]
    · refine (v.isNonarchimedean.apply_sum_le_sup q).trans (Finset.sup'_le _ _ ?_)
      intro y _
      rw [mul_comm]
      exact product (hi v y x) (hi' v z y)

lemma Fits.smul {a : s.ι → F} (h : (scalar a).Fits d) (h' : M.Fits e) :
    (a • M).Fits (d+e) :=
  (h.and h').mono fun _ hi v y x ↦ product (hi.1 v () ()) (hi.2 v y x)

lemma Budget.smul {a : s.ι → F} (h : (scalar a).Budget m) (h' : M.Budget n) :
    (a • M).Budget (m+n) := by
  obtain ⟨-,d,rd,hd⟩ := h
  obtain ⟨g,e,re,he⟩ := h'
  exact ⟨g,_,rd.add re,hd.smul he⟩

lemma Budget.scalar_mul {a b : s.ι → F} (h : (scalar a).Budget m) (h' : (scalar b).Budget n) :
    (scalar (a*b)).Budget (m+n) :=
  h.smul h'

lemma budget_scalar_one : (scalar (1 : s.ι → F)).Budget 0 :=
  budget_of_01 rfl (.of_forall fun _ _ _ ↦ .inr rfl)

section

variable (F)

lemma budget_id (X : Space s) : (id (R := F) X).Budget 0 := budget_ofFn rfl _

lemma budget_inl (h : X.grade = Y.grade) : (inl (R := F) X Y).Budget 0 :=
  budget_ofFn (max_eq_left h.ge).symm _

lemma budget_inr (h : X.grade = Y.grade) : (inr (R := F) X Y).Budget 0 :=
  budget_ofFn (max_eq_right h.le).symm _

lemma budget_fst (h : X.grade = Y.grade) : (fst (R := F) X Y).Budget 0 :=
  (budget_inl F h).transpose

lemma budget_snd (h : X.grade = Y.grade) : (snd (R := F) X Y).Budget 0 :=
  (budget_inr F h).transpose

lemma budget_braid (X Y : Space s) : (braid (R := F) X Y).Budget 0 :=
  budget_ofFn (add_comm X.grade Y.grade) _

lemma budget_assoc (X Y Z : Space s) : (assoc (R := F) X Y Z).Budget 0 :=
  budget_ofFn (add_assoc X.grade Y.grade Z.grade) _

lemma budget_lUnit (X : Space s) : (lUnit (R := F) X).Budget 0 :=
  budget_ofFn (zero_add X.grade) _

lemma budget_rUnit (X : Space s) : (rUnit (R := F) X).Budget 0 :=
  budget_ofFn (X := X.tensor (.unit s)) (Y := X) rfl _

end

/-! ### Admissibility -/

lemma Admissible.congr (h : M.Admissible) (h' : ∀ᶠ i in s.U, M i = M' i) :
    M'.Admissible :=
  h.elim fun _ hm ↦ (hm.congr h').admissible

lemma Admissible.neg (h : M.Admissible) : (-M).Admissible :=
  h.elim fun _ hm ↦ hm.neg.admissible

lemma Admissible.transpose (h : M.Admissible) : M.transpose.Admissible :=
  h.elim fun _ hm ↦ hm.transpose.admissible

lemma Admissible.add (h : M.Admissible) (h' : M'.Admissible) : (M+M').Admissible :=
  h.elim fun _ hm ↦ h'.elim fun _ hn ↦ (hm.add_sup hn).admissible

lemma Admissible.sub (h : M.Admissible) (h' : M'.Admissible) : (M-M').Admissible := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma Admissible.seq {N : Mat Y Z F} (h : M.Admissible) (h' : N.Admissible) :
    (M.seq N).Admissible :=
  h.elim fun _ hm ↦ h'.elim fun _ hn ↦ (hm.seq hn).admissible

lemma Admissible.tensor {N : Mat Z W F} (h : M.Admissible) (h' : N.Admissible) :
    (M.tensor N).Admissible :=
  h.elim fun _ hm ↦ h'.elim fun _ hn ↦ (hm.tensor hn).admissible

lemma Admissible.smul {a : s.ι → F} (h : (scalar a).Admissible) (h' : M.Admissible) :
    (a • M).Admissible :=
  h.elim fun _ hm ↦ h'.elim fun _ hn ↦ (hm.smul hn).admissible

lemma Admissible.scalar_mul {a b : s.ι → F} (h : (scalar a).Admissible)
    (h' : (scalar b).Admissible) : (scalar (a*b)).Admissible :=
  h.smul h'

lemma admission : Admission (s := s) (R := F) Admissible where
  grade h := h.grade
  congr h := h.congr
  zero g := (budget_zero g 0).admissible
  ofFn g _ := (budget_ofFn g _).admissible
  add h := h.add
  neg h := h.neg
  transpose h := h.transpose
  seq h := h.seq
  tensor h := h.tensor

end Mat

end OAI.NumberTheory.Langlands.OC
