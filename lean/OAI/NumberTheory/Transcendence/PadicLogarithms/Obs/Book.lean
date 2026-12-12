module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Geometry
public import OAI.NumberTheory.Transcendence.Tensor.Robust.TwirlSpec

/-!
# Noisy book target

Amplify by the power `t` (the same as in obs:finite). Split the
target into triangle labels for the book form of robustness.
For the non-binary data wire, trim the powered alphabet to a
power of two and duplicate the output leg locally; relative
Frobenius accuracy costs at most a constant factor for this.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Tensor Robust Real

namespace Format

variable (f : Format)

def dataBits := ⌊(f.t : ℝ) * logb 2 f.d⌋₊

abbrev Page := Option (Fin f.n)

def len : f.Page → ℕ
  | none => f.dataBits
  | some _ => f.t

def back : f.Page → Plane
  | none => dst
  | some j => f.station j

def book : Book where
  I := f.Page
  lab i :=
    { A := Fin (f.len i) → Bit
      x := src, y := dst, z := f.back i }

lemma dataBits_le : (f.dataBits : ℝ) ≤ f.t * logb 2 f.d :=
  Nat.floor_le (mul_nonneg (by positivity) f.logd)

lemma dataBits_high : f.t * logb 2 f.d ≤ (f.dataBits : ℝ) + 1 :=
  (Nat.lt_floor_add_one _).le

lemma data_exp : (2:ℝ)^(f.t * logb 2 f.d) = (f.d : ℝ)^f.t := by
  have := f.data
  rw [mul_comm, rpow_mul_natCast (by norm_num),
    rpow_logb (by norm_num) (by norm_num) (by positivity)]

lemma lab_bits (i : f.Page) : bits (f.book.lab i).A = f.len i := by
  change bits (Fin _ → Bit) = _
  rw [bits_fun]
  simp [Bit,bits]

lemma book_bits : bits f.book.Index = 3 * (f.dataBits + f.n * (f.t:ℝ)) := by
  rw [bits_pi]
  have eq (i : f.Page) : bits (f.book.lab i).Index = 3 * f.len i := by
    rw [bits_prod, bits_prod, f.lab_bits]
    ring
  change ∑ i : f.Page, bits (f.book.lab i).Index = _
  simp_rw [eq]
  rw [← Finset.mul_sum, Fintype.sum_option]
  simp [len]

lemma book_supp : f.book.layout.supp ⊆ f.sites := by
  refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun i =>
    (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Or.inl rfl)))
      ((Layout.supp_prod ..).trans (Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl))))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)))) ))
  change f.back i ∈ f.sites
  cases i with
  | none => exact Or.inr (Or.inl rfl)
  | some j => exact Or.inr (Or.inr ⟨j,rfl⟩)

lemma book_nonneg : 0 ≤ f.book.cost := by
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ (f.book.lab (i : f.Page)).cost
  exact mul_nonneg (by unfold perim3; positivity) (bits_nonneg _)

lemma book_price : (f.price + 9*f.gap) * f.t ≤ f.book.cost + 1 := by
  have eq (i : f.Page) : (f.book.lab i).cost = perim3 src dst (f.back i) * f.len i := by
    rw [Label.cost, f.lab_bits]
    rfl
  have e0 : perim3 src dst dst = 1 := by
    rw [perim3, dist_self, dist_comm dst, dist_src_dst]
    norm_num
  have total : f.n * (1 + f.gap - f.tol) ≤
      ∑ j, perim3 src dst (f.station j) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun j _ => f.perim_station j
  have slack : f.n * f.tol ≤ f.gap :=
    (mul_le_mul_of_nonneg_right f.stations_le f.tol_pos.le).trans f.u_mul_tol.le
  have big : f.price + 9*f.gap ≤ logb 2 f.d + ∑ j, perim3 src dst (f.station j) := by
    unfold price base
    linarith only [total, slack]
  change _ ≤ (∑ i : f.Page, (f.book.lab i).cost) + 1
  simp_rw [eq]
  rw [Fintype.sum_option]
  simp only [back,e0,len, ← Finset.sum_mul]
  linarith only [mul_le_mul_of_nonneg_right big (Nat.cast_nonneg f.t), f.dataBits_high]

/-! ### Local restriction -/

def dataMap : (Fin f.dataBits → Bit) ↪ (Fin f.t → Fin f.d) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Bit, Fintype.card_fin]
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) f.dataBits_le
    rw [rpow_natCast, f.data_exp] at h
    exact_mod_cast h))

def pullIdx (x : f.book.Index) : f.Raw := fun l =>
  (((fun j => (x (some j)).1 l), f.dataMap (x none).1 l),
   ((fun j => (x (some j)).2.1 l), f.dataMap (x none).2.1 l),
   fun j => (x (some j)).2.2 l)

def valid (x : f.book.Index) : Prop := (x none).2.1 = (x none).2.2

lemma pull_local : f.book.layout.Local f.raw f.pullIdx := by
  intro s x y h l
  refine ⟨fun e => Prod.ext (funext fun j => ?_) ?_,
    fun e => Prod.ext (funext fun j => ?_) ?_, fun j e => ?_⟩
  · exact congrFun ((h (some j)).1 e) l
  · exact congrFun (congrArg f.dataMap ((h none).1 e)) l
  · exact congrFun ((h (some j)).2.1 e) l
  · exact congrFun (congrArg f.dataMap ((h none).2.1 e)) l
  · exact congrFun ((h (some j)).2.2 e) l

lemma pull_inj : Set.InjOn f.pullIdx {x | f.valid x} := by
  intro x hx y hy h
  simp only [pullIdx, funext_iff, Prod.mk.injEq] at h
  funext i
  cases i with
  | none =>
    have e : (x none).2.1 = (y none).2.1 :=
      f.dataMap.injective (funext fun l => (h l).2.1.2)
    exact Prod.ext (f.dataMap.injective (funext fun l => (h l).1.2))
      (Prod.ext e ((show f.valid x from hx).symm.trans (e.trans hy)))
  | some j =>
    exact Prod.ext (funext fun l => (h l).1.1 j)
      (Prod.ext (funext fun l => (h l).2.1.1 j) (funext fun l => (h l).2.2 j))

open scoped Classical

def trim {R : Type} [Zero R] (z : f.Raw → R) (x : f.book.Index) :=
  if f.valid x then z (f.pullIdx x) else 0

lemma trim_tp {z : f.Raw → ℂ} {p : ℝ} (h : TP f.raw z p) :
    TP f.book.layout (f.trim z) p := by
  have mask : f.book.layout.At dst
      (fun x => if f.valid x then (1:ℂ) else 0) := by
    intro x y he
    exact if_congr (by simp only [valid, (he none).2.1 rfl, (he none).2.2 rfl]) rfl rfl
  rw [← zero_add p]
  exact (mask.tp.mul (h.pull f.pull_local)).congr (by simp [trim])

lemma trim_copy : f.trim (tpow f.copy f.t) = f.book.tensor := by
  funext x
  rw [trim, tpow_apply]
  simp only [valid, pullIdx, copy, Book.tensor, tpi_apply,
    Label.tensor, triple, Finset.prod_boole]
  erw [Finset.prod_boole, ← ite_and]
  refine @if_congr _ _ _ ?_ ?_ _ _ _ _ ?_ rfl rfl
  simp only [Finset.mem_univ, forall_const]
  constructor
  · rintro ⟨g,h⟩ i
    cases i with
    | none =>
      have e : (x none).1 = (x none).2.1 := f.dataMap.injective (funext fun i => (h i).2.2)
      exact ⟨e, e.trans g⟩
    | some j =>
      have e : (x (some j)).1 = (x (some j)).2.2 := funext fun i => congrFun (h i).1 j
      exact ⟨e.trans (funext fun i => (congrFun (h i).2.1 j).symm), e⟩
  · intro h
    have g (i) := (h i).1.symm.trans (h i).2
    exact ⟨g none, fun l =>
      ⟨funext fun j => congrFun (h (some j)).2 l, funext fun j => congrFun (g (some j)) l,
        congrFun (congrArg f.dataMap (h none).1) l⟩⟩

end Format

/-! ### Frobenius norm control -/

section

variable {I : Type} [Fintype I]

def frob (z : I → ℂ) := √(∑ i, ‖z i‖ ^ 2)

lemma fpos (z : I → ℂ) : 0 ≤ frob z := sqrt_nonneg _

lemma fsq (z : I → ℂ) : frob z ^ 2 = ∑ i, ‖z i‖ ^ 2 := sq_sqrt (by positivity)

lemma fadd (x y : I → ℂ) : frob (x+y) ≤ frob x + frob y := by
  simpa [EuclideanSpace.norm_eq, frob] using
    norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

lemma fpow (x : I → ℂ) (n : ℕ) : frob (tpow x n) = frob x ^ n := by
  have eq := Fintype.prod_sum (fun _ : Fin n => fun i => ‖x i‖ ^ 2)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at eq
  simp only [frob, tpow_apply, norm_prod, ← Finset.prod_pow, ← eq]
  clear eq
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, sqrt_mul (by positivity), ih, pow_succ]

def link {n : ℕ} (x : I → ℂ) (y : (Fin n → I) → ℂ) (w : Fin (n+1) → I) :=
  x (w 0) * y (fun i => w i.succ)

lemma flink {n : ℕ} (x : I → ℂ) (y : (Fin n → I) → ℂ) :
    frob (link x y) = frob x * frob y := by
  rw [frob, frob, frob, ← sqrt_mul (by positivity),
    ← (Fin.consEquiv (fun _ => I)).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp [link, mul_pow, Finset.mul_sum]

lemma fpow_error (x y : I → ℂ) {e : ℝ} (he : 0 ≤ e)
    (h : frob (x-y) ≤ e*frob y) (n : ℕ) (hn : 2*n*e ≤ 1) :
    frob (tpow x n - tpow y n) ≤ (2*n*e)*frob y ^ n := by
  induction n with
  | zero => simp [frob]
  | succ n ih =>
    have h' : 2*n*e ≤ 1 := by push_cast at hn; linarith
    have eq : tpow x (n+1) - tpow y (n+1) =
        link (x-y) (tpow x n) + link y (tpow x n - tpow y n) := by
      funext
      simp [link, Fin.prod_univ_succ]
      ring
    have gx : frob (tpow x n) ≤ 2 * frob y ^ n := by
      have t := fadd (tpow x n - tpow y n) (tpow y n)
      rw [sub_add_cancel, fpow y] at t
      linarith only [t, ih h', mul_le_mul_of_nonneg_right h' (pow_nonneg (fpos y) n)]
    rw [eq]
    refine (fadd ..).trans ?_
    rw [flink, flink]
    exact (add_le_add (mul_le_mul h gx (fpos _) (mul_nonneg he (fpos _)))
      (mul_le_mul_of_nonneg_left (ih h') (fpos _))).trans (le_of_eq (by push_cast; ring))

end

open scoped Classical

lemma label_norm (t : Label) : ∑ x, ‖t.tensor x‖ ^ 2 = (Fintype.card t.A : ℝ) := by
  simp [Label.tensor, Fintype.sum_prod_type, triple, ite_and,
    apply_ite (fun x : ℂ => ‖x‖^2), Finset.sum_ite_irrel]

lemma book_norm (b : Book) : frob b.tensor ^ 2 =
    ∏ i, (Fintype.card (b.lab i).A : ℝ) := by
  simp only [fsq, Book.tensor, tpi_apply, norm_prod, ← Finset.prod_pow]
  simp_rw [← label_norm]
  exact (Fintype.prod_sum (fun i x => ‖(b.lab i).tensor x‖ ^ 2)).symm

namespace Format

variable (f : Format)

lemma copy_norm : frob f.copy ^ 2 = 2^f.n * (f.d : ℝ) := by
  simp [fsq, Fintype.sum_prod_type, copy, apply_ite (fun x : ℂ => ‖x‖^2), ite_and,
    Finset.sum_ite_irrel]

lemma norm_ratio : frob f.copy ^ f.t ≤ 2 * frob f.book.tensor := by
  have e (i : f.Page) : (Fintype.card (f.book.lab i).A : ℝ) = 2 ^ f.len i := by
    change (Fintype.card (Fin (f.len i) → Bit) : ℝ) = _
    simp
  have g : frob f.book.tensor ^ 2 = 2^f.dataBits * ((2:ℝ)^f.n)^f.t := by
    rw [book_norm]
    change (∏ i : f.Page, (Fintype.card (f.book.lab i).A : ℝ)) = _
    simp_rw [e]
    rw [Fintype.prod_option]
    simp [len, pow_right_comm (2:ℝ) f.t f.n]
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) f.dataBits_high
  rw [f.data_exp, rpow_add_one (by norm_num), rpow_natCast] at h
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (fpos _))
  rw [pow_right_comm, f.copy_norm, mul_pow, mul_pow, g]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℝ)^f.n)^f.t),
    show 0 ≤ (2:ℝ)^f.dataBits * ((2:ℝ)^f.n)^f.t by positivity]

lemma trim_err (x y : f.Raw → ℂ) :
    frob (f.trim x - f.trim y) ≤ frob (x-y) := by
  apply le_of_sq_le_sq _ (fpos _)
  rw [fsq,fsq]
  let s := Finset.univ.filter f.valid
  calc
    _ = ∑ i ∈ s.image f.pullIdx, ‖(x-y) i‖ ^ 2 := by
      rw [Finset.sum_image]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : f.valid i <;> simp [trim,h]
      · exact f.pull_inj.mono (fun _ h => (Finset.mem_filter.mp h).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)

theorem noisy {x : f.Entry → ℂ}
    (hx : frob (x-f.copy) ≤ frob f.copy / f.u ^ 500) :
    Noisy f.book (f.trim (tpow x f.t)) where
  binary i a := by
    funext j
    exact (show ∀ z : Bit, z+z = 0 by decide) _
  width := f.width.subset f.book_supp
  error := by
    have := f.pos
    let e := 1 / f.u ^ 500
    have he : 2*f.t*e ≤ 1/4 := by
      dsimp only [e]
      rw [f.cast_t]
      field_simp
      calc
        _ ≤ f.u ^ 3 := (by norm_num : (2:ℝ) * 4 ≤ 2 ^ 3).trans
          (pow_le_pow_left₀ (by norm_num) f.two_le _)
        _ ≤ _ := pow_le_pow_right₀ f.one (by decide)
    have g : frob (f.trim (tpow x f.t) - f.book.tensor) ≤ 1/4 * (2 * frob f.book.tensor) := by
      conv_lhs => rw [← f.trim_copy]
      apply (f.trim_err ..).trans
      rw [div_eq_mul_one_div, mul_comm] at hx
      exact (fpow_error _ _ (by positivity) hx _ (he.trans (by norm_num))).trans
        (mul_le_mul he f.norm_ratio (pow_nonneg (fpos _) _) (by norm_num))
    let z := f.trim (tpow x f.t) - f.book.tensor
    change 4 * ∑ i, ‖z i‖^2 ≤ _
    rw [← fsq, ← fsq]
    change frob z ≤ _ at g
    nlinarith [fpos z]

end Format

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
