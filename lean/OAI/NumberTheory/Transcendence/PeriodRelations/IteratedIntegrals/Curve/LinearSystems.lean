module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve.Divisor
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Linear equivalence and systems

Riemann–Roch consequences for curve geometry and Abel calculation.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve

variable {X : Curve} {D E F : X.Divs} {f g : X.Fr}

/-! ## Linear equivalence -/

def LinEquivD (D E : X.Divs) : Prop :=
  ∃ f : X.Fr, f ≠ 0 ∧ divf f + D = E

namespace LinEquivD

@[refl]
lemma refl (D : X.Divs) : LinEquivD D D :=
  ⟨1,one_ne_zero, by rw [divf_one,zero_add]⟩

lemma deg_eq [Points] (h : LinEquivD D E) : deg D = deg E := by
  obtain ⟨f,-,rfl⟩ := h
  rw [map_add,deg_divf,zero_add]

lemma add_right (F : X.Divs) : LinEquivD (D + F) (E + F) ↔ LinEquivD D E := by
  simp only [LinEquivD, ← add_assoc, add_left_inj]

lemma add_left (F : X.Divs) : LinEquivD (F + D) (F + E) ↔ LinEquivD D E := by
  rw [add_comm F, add_comm F, add_right]

lemma sub_iff : LinEquivD (D - E) 0 ↔ LinEquivD D E := by
  rw [← add_right E, sub_add_cancel, zero_add]

variable [DivOrder]

@[symm] lemma symm (h : LinEquivD D E) : LinEquivD E D := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f⁻¹,inv_ne_zero hf, by rw [divf_inv, neg_add_cancel_left]⟩

@[trans] lemma trans (h : LinEquivD D E) (h' : LinEquivD E F) : LinEquivD D F := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := h'
  exact ⟨g * f,mul_ne_zero hg hf, by rw [divf_mul hg hf, add_assoc]⟩

instance : Trans (@LinEquivD X) (@LinEquivD X) (@LinEquivD X) :=
  ⟨trans⟩

lemma add {D' E' : X.Divs} (h : LinEquivD D E) (h' : LinEquivD D' E') :
    LinEquivD (D + D') (E + E') :=
  ((add_right D').mpr h).trans ((add_left E).mpr h')

lemma neg_iff : LinEquivD (-D) (-E) ↔ LinEquivD D E := by
  rw [← sub_iff, neg_sub_neg, sub_iff]
  exact ⟨symm,symm⟩

lemma sub {D' E' : X.Divs} (h : LinEquivD D E) (h' : LinEquivD D' E') :
    LinEquivD (D - D') (E - E') := by
  simpa only [sub_eq_add_neg] using h.add (neg_iff.mpr h')

end LinEquivD

section
variable [DivOrder]

lemma mul_mem_systemD_iff (hf : f ≠ 0) (D : X.Divs) :
    g * f ∈ systemD D ↔ g ∈ systemD (divf f + D) := by
  by_cases h : g = 0
  · simp [h]
  rw [mem_systemD_iff (mul_ne_zero h hf), mem_systemD_iff h, divf_mul h hf, add_assoc]

lemma mul_mem_systemD (hf : f ∈ systemD D) (hg : g ∈ systemD E) :
    f * g ∈ systemD (D + E) := by
  by_cases h : g = 0
  · simp [h]
  rw [mul_mem_systemD_iff h, add_left_comm]
  exact systemD_mono (le_add_of_nonneg_right ((mem_systemD_iff h E).mp hg)) hf

lemma div_mem_systemD_iff (hf : f ≠ 0) (D : X.Divs) :
    g / f ∈ systemD (divf f + D) ↔ g ∈ systemD D := by
  rw [← mul_mem_systemD_iff hf, div_mul_cancel₀ _ hf]

/-- Identification by multiplication, L(div f + D) ≃ L(D). -/
def systemEquiv (hf : f ≠ 0) (h : divf f + D = E) :
    systemD E ≃ₗ[qbar] systemD D where
  toFun g := ⟨g.val * f, (mul_mem_systemD_iff hf D).mpr (by rw [h]; exact g.property)⟩
  invFun g := ⟨g.val / f, by rw [← h, div_mem_systemD_iff hf]; exact g.property⟩
  map_add' _ _ := Subtype.ext (add_mul ..)
  map_smul' _ _ := Subtype.ext (smul_mul_assoc ..)
  left_inv _ := Subtype.ext (mul_div_cancel_right₀ _ hf)
  right_inv _ := Subtype.ext (div_mul_cancel₀ _ hf)

@[simp]
lemma systemEquiv_val (hf : f ≠ 0) (h : divf f + D = E) (g : systemD E) :
    (systemEquiv hf h g).val = g.val * f := rfl

@[simp]
lemma systemEquiv_symm_val (hf : f ≠ 0) (h : divf f + D = E) (g : systemD D) :
    ((systemEquiv hf h).symm g).val = g.val / f := rfl

lemma LinEquivD.len_eq (h : LinEquivD D E) : len D = len E := by
  obtain ⟨f,hf,h⟩ := h
  exact (systemEquiv hf h).finrank_eq.symm

lemma one_mem_systemD : 1 ∈ systemD D ↔ 0 ≤ D := by
  rw [mem_systemD_iff one_ne_zero, divf_one, zero_add]

lemma systemD_zero : systemD (0 : X.Divs) = Submodule.span qbar {1} := by
  apply le_antisymm
  · intro f hf
    rw [mem_systemD, add_zero, nonneg_divf_iff] at hf
    rcases hf with rfl|⟨z,rfl⟩
    · exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton.mpr ⟨z, (Algebra.algebraMap_eq_smul_one z).symm⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (one_mem_systemD.mpr le_rfl))

@[simp] lemma len_zero : len (0 : X.Divs) = 1 := by
  rw [len, systemD_zero, finrank_span_singleton one_ne_zero]

lemma divf_eq_divf (hf : f ≠ 0) (hg : g ≠ 0) :
    divf f = divf g ↔ ∃ c : qbar, c ≠ 0 ∧ c • f = g := by
  constructor
  · intro h
    have : divf (g / f) = 0 := by rw [divf_div hg hf,h,sub_self]
    obtain ⟨c,hc⟩ := divf_eq_zero_iff.mp this
    refine ⟨c, fun e => div_ne_zero hg hf (by rw [← hc,e,map_zero]), ?_⟩
    rw [Algebra.smul_def,hc,div_mul_cancel₀ _ hf]
  · rintro ⟨c,hc,rfl⟩; exact (divf_smul hc f).symm

end

section
variable [RiemannRoch]

lemma len_mono : Monotone (len (X := X)) :=
  fun _ _ h => Submodule.finrank_mono (systemD_mono h)

lemma systemD_eq_of_le (h : D ≤ E) (hl : len E ≤ len D) :
    systemD D = systemD E :=
  Submodule.eq_of_le_of_finrank_le (systemD_mono h) hl

lemma len_pos : 0 < len D ↔ ∃ f ∈ systemD D, f ≠ 0 := by
  rw [len, Module.finrank_pos_iff]
  rw [nontrivial_iff_exists_ne (0 : systemD D)]
  simp [Subtype.exists]

lemma len_pos_iff_effective : 0 < len D ↔ ∃ E, LinEquivD D E ∧ 0 ≤ E := by
  constructor
  · intro h
    obtain ⟨f,h,hf⟩ := len_pos.mp h
    exact ⟨_, ⟨f,hf,rfl⟩, (mem_systemD_iff hf D).mp h⟩
  · rintro ⟨E,he,h⟩
    rw [he.len_eq]
    exact (len_zero (X := X)).symm.trans_le (len_mono h)

lemma len_pos_iff_triv (h : deg D ≤ 0) : 0 < len D ↔ LinEquivD D 0 := by
  rw [len_pos_iff_effective]
  constructor
  · rintro ⟨E,he,hn⟩
    rw [eq_of_le_of_deg_eq hn (by
      rw [map_zero]; exact (deg_nonneg hn).antisymm (he.deg_eq ▸ h))]
    exact he
  · intro he; exact ⟨0,he,le_rfl⟩

lemma len_of_neg (h : deg D < 0) : len D = 0 := by
  by_contra! hp
  have := ((len_pos_iff_triv h.le).mp (Nat.pos_of_ne_zero hp)).deg_eq
  exact h.ne (this.trans (map_zero _))

lemma len_lower (D : X.Divs) : deg D + 1 - X.genus ≤ (len D : ℤ) := by
  obtain ⟨_,ht⟩ := exists_nonconstant_pen X
  rw [← rr ht D]
  omega

lemma len_high (h : 2 * (X.genus : ℤ) - 2 < deg D) :
    (len D : ℤ) = deg D + 1 - X.genus := by
  obtain ⟨t,ht⟩ := exists_nonconstant_pen X
  rw [← rr ht D, len_of_neg (D := logDiv t - D), Nat.cast_zero, sub_zero]
  rwa [map_sub, deg_logDiv ht, sub_neg]

lemma len_pos_high (h : (X.genus : ℤ) ≤ deg D) : 0 < len D := by
  have := len_lower D
  omega

lemma exists_complement (h : (X.genus : ℤ) ≤ deg E - deg D) :
    ∃ F, 0 ≤ F ∧ LinEquivD E (D + F) := by
  obtain ⟨F,hF,hn⟩ := len_pos_iff_effective.mp (len_pos_high (D := E - D)
    (by rwa [map_sub]))
  exact ⟨F, hn, by simpa using (LinEquivD.add_left D).mpr hF⟩

lemma len_logDiv (ht : Nonconstant (pen f)) : len (logDiv f) = X.genus := by
  have h := rr ht 0
  rw [len_zero,map_zero,sub_zero] at h
  omega

lemma len_special (ht : Nonconstant (pen f)) (hd : 2 * (X.genus : ℤ) - 2 ≤ deg D)
    (hn : ¬ LinEquivD (logDiv f) D) :
    (len D : ℤ) = deg D + 1 - X.genus := by
  have h : ¬0 < len (logDiv f - D) := by
    rwa [len_pos_iff_triv (by rwa [map_sub,deg_logDiv ht,sub_nonpos]), LinEquivD.sub_iff]
  have := rr ht D
  omega

lemma len_eq_one_iff (hn : 0 ≤ D) :
    len D = 1 ↔ ∀ E, 0 ≤ E → LinEquivD D E → E = D := by
  constructor
  · rintro hd _ he ⟨f,hf,rfl⟩
    have hf' := (mem_systemD_iff hf D).mpr he
    rw [← systemD_eq_of_le hn (by rw [len_zero, hd]),
      mem_systemD_iff hf, add_zero, nonneg_divf_iff, ← divf_eq_zero_iff] at hf'
    rw [hf',zero_add]
  · intro h
    have e : systemD 0 = systemD D := by
      refine (systemD_mono hn).antisymm ?_
      intro f hf
      by_cases hz : f = 0
      · rw [hz]; exact Submodule.zero_mem _
      have he := h _ ((mem_systemD_iff hz D).mp hf) ⟨f,hz,rfl⟩
      rw [add_eq_right] at he
      rw [mem_systemD_iff hz, he, add_zero]
    rw [len, ← e]
    exact len_zero

end

/-! ## Moving -/

section

variable {α : Type}

/-- Reduced divisor on finite set. -/
def reduced (s : Finset α) : α →₀ ℤ := ∑ x ∈ s, Finsupp.single x 1

@[simp] lemma reduced_empty : reduced (∅ : Finset α) = 0 := by simp [reduced]

@[simp] lemma reduced_singleton (x : α) : reduced {x} = Finsupp.single x 1 := by simp [reduced]

lemma reduced_apply [DecidableEq α] (s : Finset α) (x : α) :
    reduced s x = if x ∈ s then 1 else 0 := by simp [reduced,Finsupp.single_apply]

lemma reduced_mem {s : Finset α} {x : α} (hx : x ∈ s) : reduced s x = 1 := by
  classical
  rw [reduced_apply,ite_eq_left hx]

lemma reduced_notMem {s : Finset α} {x : α} (hx : x ∉ s) : reduced s x = 0 := by
  classical
  rw [reduced_apply,ite_eq_right hx]

lemma reduced_nonneg (s : Finset α) : 0 ≤ reduced s := by
  classical
  intro x
  rw [Finsupp.coe_zero,Pi.zero_apply,reduced_apply]
  split <;> decide

@[simp] lemma support_reduced (s : Finset α) : (reduced s).support = s := by
  classical
  ext
  simp [Finsupp.mem_support_iff,reduced_apply]

@[simp] lemma deg_reduced (s : Finset α) : deg (reduced s) = s.card := by
  simp [reduced]

lemma reduced_le {s : Finset α} {E : α →₀ ℤ} (h : 0 ≤ E) :
    reduced s ≤ E ↔ ∀ x ∈ s, E x ≠ 0 := by
  constructor
  · intro hle x hx
    exact ((show (0 : ℤ) < reduced s x from (reduced_mem hx).symm ▸ zero_lt_one).trans_le
      (hle x)).ne'
  · intro ha x
    by_cases hx : x ∈ s
    · rw [reduced_mem hx]
      have : 0 ≤ E x := h x
      have := ha x hx
      omega
    · rw [reduced_notMem hx]; exact h x

end

lemma single_one_nonneg {α : Type} (x : α) : 0 ≤ Finsupp.single x (1 : ℤ) :=
  reduced_singleton x ▸ reduced_nonneg {x}

lemma mem_systemD_sub_reduced [DivOrder] (hf : f ≠ 0) (hm : f ∈ systemD D) (s : Finset X.P) :
    f ∈ systemD (D - reduced s) ↔ ∀ x ∈ s, (divf f + D) x ≠ 0 := by
  rw [mem_systemD_iff hf, ← add_sub_assoc, sub_nonneg, reduced_le]
  exact (mem_systemD_iff hf D).mp hm

lemma mem_systemD_sub_single [DivOrder] (hf : f ≠ 0) (hm : f ∈ systemD D) (x : X.P) :
    f ∈ systemD (D - Finsupp.single x 1) ↔ (divf f + D) x ≠ 0 := by
  rw [← reduced_singleton, mem_systemD_sub_reduced hf hm]
  simp only [Finset.mem_singleton, forall_eq]

lemma systemD_sub_single [DivOrder] (D : X.Divs) (x : X.P) :
    systemD (D - Finsupp.single x 1) ≤ systemD D :=
  systemD_mono (sub_le_self _ (single_one_nonneg x))

section
variable [RiemannRoch]

lemma len_sub_lt {x : X.P} (hf : f ≠ 0) (hm : f ∈ systemD D)
    (hx : (divf f + D) x = 0) : len (D - Finsupp.single x 1) < len D := by
  by_contra! h
  have he := systemD_eq_of_le (sub_le_self _ (single_one_nonneg x)) h
  exact (mem_systemD_sub_single hf hm x).mp (by rw [he]; exact hm) hx

lemma len_sub_high (hd : 2 * (X.genus : ℤ) ≤ deg D) (x : X.P) :
    len (D - Finsupp.single x 1) + 1 = len D := by
  have a := len_high (D := D - Finsupp.single x 1) (by rw [map_sub,deg_single]; omega)
  rw [map_sub,deg_single] at a
  have b := len_high (D := D) (by omega)
  omega

lemma exists_avoid {s : Finset X.P} (hd : 0 < len D)
    (h : ∀ x ∈ s, len (D - Finsupp.single x 1) < len D) :
    ∃ f ∈ systemD D, f ≠ 0 ∧ ∀ x ∈ s, (divf f + D) x = 0 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · obtain ⟨f,hm,hf⟩ := len_pos.mp hd
    exact ⟨f,hm,hf, by simp⟩
  let P (x : s) := Submodule.comap (systemD D).subtype
    (systemD (D - Finsupp.single x.val 1))
  have hn (x : s) : P x ≠ ⊤ := by
    intro he
    have e : systemD _ = systemD D := (systemD_sub_single D x.val).antisymm fun f hm =>
      show (⟨f,hm⟩ : systemD D) ∈ P x by rw [he]; trivial
    exact (h x x.property).ne (by rw [len,e,len])
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hn
  have ha' : f.val ≠ 0 := fun e => hf ⟨a,ha⟩ ((Subtype.ext e : f = 0) ▸ Submodule.zero_mem _)
  refine ⟨f.val,f.property,ha',fun x hx => ?_⟩
  by_contra hn
  exact hf ⟨x,hx⟩ ((mem_systemD_sub_single ha' f.property x).mpr hn)

lemma exists_avoid_high (hd : 2 * (X.genus : ℤ) ≤ deg D) (s : Finset X.P) :
    ∃ f ∈ systemD D, f ≠ 0 ∧ ∀ x ∈ s, (divf f + D) x = 0 := by
  apply exists_avoid (len_pos_high (by omega))
  intro x _
  exact (len_sub_high hd x).le

lemma exists_equiv_high (hd : 2 * (X.genus : ℤ) ≤ deg D) (s : Finset X.P) :
    ∃ E, 0 ≤ E ∧ LinEquivD D E ∧ ∀ x ∈ s, E x = 0 := by
  obtain ⟨f,hm,hf,h⟩ := exists_avoid_high hd s
  exact ⟨_, (mem_systemD_iff hf D).mp hm, ⟨f,hf,rfl⟩, h⟩

lemma approx_divf (s : Finset X.P) (m : X.P → ℤ) :
    ∃ f : X.Fr, f ≠ 0 ∧ ∀ x ∈ s, divf f x = m x := by
  classical
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset s
  let D := ∑ x ∈ s, Finsupp.single x (-m x)
  let E := D + Finsupp.single y (2 * (X.genus : ℤ) - deg D)
  have hd : 2 * (X.genus : ℤ) ≤ deg E := by
    rw [show E = _ from rfl, map_add, deg_single]; omega
  obtain ⟨f,-,hf,h⟩ := exists_avoid_high hd s
  refine ⟨f,hf,fun x hx => ?_⟩
  have hne : y ≠ x := by rintro rfl; exact hy hx
  have hz : E x = -m x := by simp [E,D,Finsupp.single_apply,hx,hne]
  specialize h x hx
  rw [Finsupp.add_apply,hz] at h
  omega

private lemma cut_to_zero_aux (D : X.Divs) (s : Finset X.P) (n : ℕ) (h : len D ≤ n) :
    ∃ E, 0 ≤ E ∧ deg E = n ∧ (∀ x ∈ s, E x = 0) ∧ len (D - E) = 0 := by
  classical
  induction n generalizing D with
  | zero => exact ⟨0, le_rfl, by simp, by simp, by rw [sub_zero]; omega⟩
  | succ n ih =>
      obtain ⟨y,hy,h'⟩ : ∃ y ∉ s, len (D - Finsupp.single y 1) ≤ n := by
        by_cases hp : 0 < len D
        · obtain ⟨f,hm,hf⟩ := len_pos.mp hp
          obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset (s ∪ (divf f + D).support)
          rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hy
          exact ⟨y,hy.1, Nat.le_of_lt_succ ((len_sub_lt hf hm hy.2).trans_le h)⟩
        · obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset s
          exact ⟨y, hy,(len_mono (sub_le_self _ (single_one_nonneg _))).trans (by omega)⟩
      obtain ⟨E,he,hd,hs,hl⟩ := ih _ h'
      refine ⟨Finsupp.single y 1 + E, add_nonneg (single_one_nonneg _) he, ?_, ?_, ?_⟩
      · rw [map_add,deg_single, hd]; omega
      · intro x hx
        have hne : y ≠ x := by rintro rfl; exact hy hx
        rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right hne, hs x hx, zero_add]
      · rwa [← sub_sub]

lemma exists_len_one (s : Finset X.P) :
    ∃ E : X.Divs, 0 ≤ E ∧ deg E = X.genus ∧ (∀ x ∈ s, E x = 0) ∧ len E = 1 := by
  obtain ⟨t,ht⟩ := exists_nonconstant_pen X
  obtain ⟨E,he,hd,hs,hl⟩ := cut_to_zero_aux _ s _ (len_logDiv ht).le
  have := rr ht E
  exact ⟨E,he,hd,hs,by omega⟩

end

/-! ## Restriction -/

variable {s : Finset X.P}

/-- Evaluation on a reduced divisor disjoint from support of D. -/
def evalOn [DivOrder] (h : ∀ x ∈ s, D x = 0) :
    systemD D →ₗ[qbar] (s → qbar) :=
  LinearMap.pi fun x => evalSystem (h x x.property).le

@[simp] lemma evalOn_apply [DivOrder] (h : ∀ x ∈ s, D x = 0) (f : systemD D) (x : s) :
    evalOn h f x = evalf f.val x := rfl

lemma evalOn_ker [DivOrder] (h : ∀ x ∈ s, D x = 0) :
    LinearMap.ker (evalOn h) =
      (systemD (D - reduced s)).comap (systemD D).subtype := by
  ext ⟨f,hf⟩
  by_cases hz : f = 0
  · subst f; exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply,
    mem_systemD_sub_reduced hz hf, funext_iff, Subtype.forall]
  refine forall₂_congr fun x hx => ?_
  rw [evalOn_apply, Pi.zero_apply, Finsupp.add_apply, h x hx, add_zero]
  exact (not_iff_comm.mp (evalf_ne_zero_iff hz)).symm

variable [RiemannRoch]

lemma rank_evalOn (h : ∀ x ∈ s, D x = 0) :
    Module.finrank qbar (LinearMap.range (evalOn h)) + len (D - reduced s) = len D := by
  have hr := (evalOn h).finrank_range_add_finrank_ker
  have hs := systemD_mono (sub_le_self D (reduced_nonneg s))
  rw [evalOn_ker, (Submodule.comapSubtypeEquivOfLe hs).finrank_eq] at hr
  exact hr

lemma evalOn_surj (h : ∀ x ∈ s, D x = 0)
    (hl : s.card + len (D - reduced s) = len D) :
    Function.Surjective (evalOn h) := by
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  exact Nat.add_right_cancel ((rank_evalOn h).trans hl.symm)

lemma evalOn_surj_high (h : ∀ x ∈ s, D x = 0)
    (hd : 2 * (X.genus : ℤ) - 2 + s.card < deg D) :
    Function.Surjective (evalOn h) := by
  have h₁ := len_high (D := D) (by omega)
  have h₂ := len_high (D := D - reduced s) (by rw [map_sub,deg_reduced]; omega)
  rw [map_sub,deg_reduced] at h₂
  exact evalOn_surj h (by omega)

lemma approx_evalf (s : Finset X.P) (v : s → qbar) :
    ∃ f : X.Fr, f ≠ 0 ∧ ∀ x : s, 0 ≤ divf f x ∧ evalf f x = v x := by
  classical
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset s
  let s' := insert x s
  obtain ⟨y,hy⟩ := Infinite.exists_notMem_finset s'
  let D := Finsupp.single y (2 * (X.genus : ℤ) + s'.card)
  have h (z) (hz : z ∈ s') : D z = 0 := by
    have hne : y ≠ z := by rintro rfl; exact hy hz
    simp [D,hne]
  obtain ⟨f,hf⟩ := evalOn_surj_high h (by unfold D; rw [deg_single]; omega)
    (fun z => if h : z.val ∈ s then v ⟨z,h⟩ else 1)
  refine ⟨f.val, ?_, ?_⟩
  · intro e
    have hx' := congrFun hf ⟨x,Finset.mem_insert_self ..⟩
    simp [hx,e] at hx'
  · intro z
    let z' : s' := ⟨z.val,Finset.mem_insert_of_mem z.property⟩
    refine ⟨divf_nonneg_of_mem (h _ z'.property).le f.property,?_⟩
    simpa only [evalOn_apply, z', dite_eq_left z.property, Subtype.coe_eta] using congrFun hf z'

/-! ## Ordinary and exceptional images -/

variable {t u : X.Fr}

lemma evalOn_surj_ordinary (ht : Nonconstant (pen t)) (h : ∀ x ∈ s, D x = 0)
    (hd : 2 * (X.genus : ℤ) - 2 + s.card ≤ deg D)
    (hn : ¬ LinEquivD (logDiv t + reduced s) D) :
    Function.Surjective (evalOn h) := by
  apply evalOn_surj
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have := hs.card_pos
  have h₁ := len_high (D := D) (by omega)
  have hn' : ¬ LinEquivD (logDiv t) (D - reduced s) := by
    rwa [← LinEquivD.add_right (reduced s), sub_add_cancel]
  have h₂ := len_special ht (by rw [map_sub,deg_reduced];omega) hn'
  rw [map_sub,deg_reduced] at h₂
  omega

lemma special_divf (ht : Nonconstant (pen t)) (h : ∀ x ∈ s, D x = 0)
    (hs : (divf t).support ⊆ s)
    (he : divf u + (logDiv t + reduced s) = D)
    {x : X.P} (hx : divf t x ≠ 0) :
    divf u x = 0 := by
  have hm := hs (Finsupp.mem_support_iff.mpr hx)
  have hd := h x hm
  rw [← he,Finsupp.add_apply,Finsupp.add_apply,ht.logDiv_eq hx,reduced_mem hm] at hd
  omega

lemma restricted_relation (ht : Nonconstant (pen t)) (h : ∀ x ∈ s, D x = 0)
    (hs : (divf t).support ⊆ s)
    (he : divf u + (logDiv t + reduced s) = D)
    (f : systemD D)
    (hz : ∀ x : s, divf t x = 0 → evalOn h f x = 0) :
    ∑ x : s, (divf t x : qbar) * evalf u x * evalOn h f x = 0 := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  rcases f with ⟨f,hf⟩
  simp only [evalOn_apply] at hz ⊢
  by_cases hn : f = 0
  · simp [hn]
  rw [Finset.sum_coe_sort s (fun x : X.P =>
    (divf t x : qbar) * evalf u x * evalf f x)]
  rw [← Finset.sum_subset hs]
  swap
  · intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx]
    simp
  have hi (x : X.P) :
      0 ≤ divf u x + divf f x + logDiv t x + reduced s x := by
    have h' := (mem_systemD_iff hn D).mp hf x
    rw [← he] at h'
    simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h'
    omega
  rw [← log_sum ht (u * f)]
  · apply Finset.sum_congr rfl
    intro x hx
    rw [evalf_mul_of_left (special_divf ht h hs he (Finsupp.mem_support_iff.mp hx)), mul_assoc]
  · intro x hx
    rw [divf_mul hu hn,Finsupp.add_apply,special_divf ht h hs he hx,zero_add]
    exact divf_nonneg_of_mem (h x (hs (Finsupp.mem_support_iff.mpr hx))).le hf
  · intro x hx
    rw [divf_mul hu hn,Finsupp.add_apply]
    by_cases hm : x ∈ s
    · have hd := h x hm
      have hz' : divf f x ≠ 0 :=
        mt (evalf_ne_zero_iff hn).mpr (not_not.mpr (hz ⟨x,hm⟩ hx))
      have := divf_nonneg_of_mem hd.le hf
      rw [← he,Finsupp.add_apply,Finsupp.add_apply,reduced_mem hm] at hd
      omega
    · simpa only [reduced_notMem hm,add_zero] using hi x

omit [RiemannRoch] in
private lemma relation_helper {k ι V : Type} [Field k] [Fintype ι]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (E : V →ₗ[k] (ι → k))
    (surj : ∀ (w : ι → k) (i : ι), ∃ v, ∀ j ≠ i, E v j = w j)
    (r : ι → k) (p : ι → Prop)
    (hr : ∀ v, (∀ i, ¬ p i → E v i = 0) → ∑ i, r i * E v i = 0)
    (i₀ : ι) (hp : p i₀) (hne : r i₀ ≠ 0) :
    ∃ c : ι → k, (∀ i, c i ≠ 0) ∧ (∀ i, p i → c i = r i) ∧
      ∀ w, w ∈ LinearMap.range E ↔ ∑ i, c i * w i = 0 := by
  classical
  let e (i : ι) : V →ₗ[k] k := (LinearMap.proj i).comp E
  have e_apply i v : e i v = E v i := rfl
  let s (i : ι) : k := if p i then 0 else 1
  have h : ⨅ i, LinearMap.ker (s i • e i) ≤ LinearMap.ker (∑ i, r i • e i) := by
    intro v hv
    simp only [Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sum_apply,
      LinearMap.smul_apply,e_apply,smul_eq_mul] at hv ⊢
    exact hr v fun i hi => by simpa [s,hi] using hv i
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker h)
  let c (i : ι) := r i - a i * s i
  have hc (v : V) : ∑ i, c i * E v i = 0 := by
    simp only [c,sub_mul,mul_assoc,Finset.sum_sub_distrib,sub_eq_zero]
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,e_apply,smul_eq_mul] using
      LinearMap.congr_fun ha.symm v
  have hc₀ : c i₀ ≠ 0 := by simpa [c,s,hp]
  refine ⟨c, ?_, fun i hi => by simp [c,s,hi], fun w => ⟨?_,?_⟩⟩
  · intro i hi
    obtain ⟨v,hv⟩ := surj (fun j => if j = i₀ then 1 else 0) i
    have z : ∑ j, c j * (if j = i₀ then 1 else 0) = 0 := by
      refine Eq.trans ?_ (hc v)
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · simp [hji,hi]
      · rw [hv j hji]
    exact hc₀ (by simpa using z)
  · rintro ⟨v,rfl⟩; exact hc v
  · intro hw
    obtain ⟨v,hv⟩ := surj w i₀
    refine ⟨v,funext fun i => ?_⟩
    by_cases hi : i = i₀
    · subst i
      apply sub_eq_zero.mp
      apply (mul_eq_zero_iff_left hc₀).mp
      have hz : ∑ j, c j * (E v j - w j) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hc, hw, sub_self]
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)
        (fun j _ h => by rw [hv j h, sub_self, mul_zero])] at hz
      exact hz
    · exact hv i hi

lemma evalOn_omit (h : ∀ x ∈ s, D x = 0)
    (hd : 2 * (X.genus : ℤ) - 2 + s.card ≤ deg D)
    (w : s → qbar) (x : s) :
    ∃ f, ∀ y ≠ x, evalOn h f y = w y := by
  classical
  have h' (z) (hz : z ∈ s.erase x) := h z (Finset.mem_of_mem_erase hz)
  have sur := evalOn_surj_high h' (by
    rw [Finset.card_erase_of_mem x.property]
    have : 0 < s.card := Finset.card_pos.mpr ⟨_,x.property⟩
    omega)
  obtain ⟨f,hf⟩ := sur (fun y => w ⟨y,Finset.mem_of_mem_erase y.property⟩)
  exact ⟨f, fun y hy => congrFun hf ⟨y,
    Finset.mem_erase.mpr ⟨fun e => hy (Subtype.ext e), y.property⟩⟩⟩

/-- Exceptional image with normalization for Belyi Abel calculation. -/
lemma evalOn_special (ht : Nonconstant (pen t)) (h : ∀ x ∈ s, D x = 0)
    (hs : (divf t).support ⊆ s) (hu : u ≠ 0)
    (he : divf u + (logDiv t + reduced s) = D) :
    ∃ c : s → qbar, (∀ x, c x ≠ 0) ∧
      (∀ x : s, divf t x ≠ 0 → c x = (divf t x : qbar) * evalf u x) ∧
      (∀ w, w ∈ LinearMap.range (evalOn h) ↔ ∑ x, c x * w x = 0) := by
  obtain ⟨x,hx⟩ := ht.surjective P1.ptInfty
  have hn := (divf_neg_iff.mpr hx).ne
  refine relation_helper (evalOn h) (evalOn_omit h ?_)
    (fun x => divf t x * evalf u x) (fun x => divf t x ≠ 0)
    (fun f hz => restricted_relation ht h hs he f fun y hy => hz y (not_not.mpr hy))
    ⟨x,hs (Finsupp.mem_support_iff.mpr hn)⟩ hn ?_
  · rw [← he,map_add,deg_divf,zero_add,map_add,deg_logDiv ht,deg_reduced]
  · change (divf t x : qbar) * evalf u x ≠ 0
    exact mul_ne_zero (by exact_mod_cast hn)
      ((evalf_ne_zero_iff hu).mpr (special_divf ht h hs he hn))

end OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Curve
