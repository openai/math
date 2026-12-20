module

public import OAI.NumberTheory.ShaFiniteness.FS.Branch
public import OAI.NumberTheory.ShaFiniteness.Op.Power
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Paint

Archimedean spectator data: an internal matrix at each complex place.
We measure growth in units n, as for Op.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Growth NumberField

namespace OAI.NumberTheory.ShaFiniteness.Arch

abbrev Paint (D : Script) := InfinitePlace D.K → HMatrix D.S D.S ℂ

/-- Archimedean matrix of a pure operator. -/
def wet (D : Script) (f : D.R) : Paint D := fun v =>
  ★[m := f.matrix](m.map v.embedding)

variable {D : Script}

namespace Paint

variable {S : Obj.{0}}

/-- Entry bound -/
@[internal] def Lip (m : HMatrix S S ℂ) (x : ℝˢ) : Prop :=
  ★(∀ i j, ‖m i j‖ ≤ Real.exp x)

namespace Lip

variable {m m' : HMatrix S S ℂ} {x y : ℝˢ}

lemma mono (h : Lip m x) (le : x ≤ y) : Lip m y := by
  standardize with h le
  exact fun i j => (h i j).trans (Real.exp_le_exp.mpr le)

lemma zero : Lip (0 : HMatrix S S ℂ) x := by
  standardize; intro i j
  simp [Real.exp_nonneg]

lemma neg (h : Lip m x) : Lip (-m) x := by
  standardize with h
  simpa

lemma add (h : Lip m x) (k : Lip m' x) : Lip (m + m') (x+1) := by
  standardize with h k
  intro i j

  refine (norm_add_le ..).trans ((add_le_add (h i j) (k i j)).trans ?_)
  rw [Real.exp_add, ← mul_two]
  gcongr
  linarith [Real.add_one_le_exp 1]

lemma mul [HIdx S] [ne : Nonempty S] (h : Lip m x) (k : Lip m' y) :
    Lip (m * m') (x + y + hlog (hcard S)) := by
  standardize with h k ne
  intro i j
  rw [Matrix.mul_apply, Real.exp_add, Real.exp_add, Real.exp_log (by exact_mod_cast Nat.card_pos)]
  refine (norm_sum_le ..).trans ?_
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  simp_rw [norm_mul]
  gcongr
  · exact h ..
  · exact k ..

end Lip

/-- Upper growth at all places. -/
def Rate (M : Paint D) (c : ℝ) : Prop :=
  ∀ v, ∃ x, Lip (M v) x ∧ HasSt (x/D.n) c

lemma st_std (D : Script) (c : ℝ) : HasSt ((D.n * std c)/D.n) c := by
  rw [mul_comm, mul_div_cancel_right₀ _ (Op.cast_pos (Fits.large D.S)).ne']
  exact .of_std c

namespace Rate

variable {c d : ℝ} {M N : Paint D}

lemma zero : Rate (0 : Paint D) c := fun _ => ⟨_,Lip.zero,st_std D c⟩

lemma neg (h : Rate M c) : Rate (-M) c := by
  intro v; obtain ⟨x,hx,e⟩ := h v; exact ⟨x,hx.neg,e⟩


lemma mono (h : Rate M c) (le : c ≤ d) : Rate M d := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  refine ⟨_, hx.mono (le_max_left _ (D.n * std d)), ?_⟩
  rw [← max_div_div_right (Op.cast_nonneg _)]
  simpa [le] using e.max (st_std D d)

lemma add (h : Rate M c) (k : Rate N c) : Rate (M+N) c := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  obtain ⟨y,hy,e'⟩ := k v
  refine ⟨_, (hx.mono (le_max_left x y)).add (hy.mono (le_max_right ..)), ?_⟩
  rw [add_div, ← max_div_div_right (Op.cast_nonneg _)]
  simpa using (e.max e').add (Op.st_div_of_small (Fits.large D.S) (Fits.large D.S))

lemma sub (h : Rate M c) (k : Rate N c) : Rate (M-N) c := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma mul (h : Rate M c) (k : Rate N d) : Rate (M*N) (c+d) := by
  intro v
  obtain ⟨x,hx,e⟩ := h v
  obtain ⟨y,hy,e'⟩ := k v
  refine ⟨_, hx.mul hy, ?_⟩
  rw [add_div, add_div]
  simpa using (e.add e').add (Op.st_div_of_small (Fits.large D.S) Fits.small)

lemma sum {ι : Type*} {f : ι → Paint D} {s : Finset ι} (h : ∀ i ∈ s, Rate (f i) c) :
    Rate (∑ i ∈ s, f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma uniform (h : Rate M c) : ∃ x, (∀ v, Lip (M v) x) ∧ HasSt (x/D.n) c := by
  choose x hx e using h
  obtain ⟨v,hv⟩ := Finite.exists_max x
  exact ⟨_, fun w => (hx w).mono (hv w),e v⟩

end Rate

end Paint

open Paint

variable (D) (f g : D.R)

@[simp] lemma wet_add : wet D (f+g) = wet D f + wet D g := by
  funext v; rw [Pi.add_apply]; unfold wet; standardize; ext; simp

@[simp] lemma wet_neg : wet D (-f) = -wet D f := by
  funext v; rw [Pi.neg_apply]; unfold wet; standardize; ext; simp

@[simp] lemma wet_sub : wet D (f-g) = wet D f - wet D g := by simp [sub_eq_add_neg]

@[simp] lemma wet_zero : wet D 0 = 0 := by simpa using wet_sub D 1 1

@[simp] lemma wet_one : wet D 1 = 1 := by
  funext v; rw [Pi.one_apply]; unfold wet; standardize; ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

variable {f g} {c : ℝ} {x : ℝˢ}

lemma wet_mul (h : f.Pure) (k : g.Pure) : wet D (f*g) = wet D f * wet D g := by
  funext v; rw [Pi.mul_apply]; unfold wet
  have e := h.matrix_mul k
  standardize with e
  rw [e]
  ext; simp [Matrix.mul_apply]

lemma rate_wet (h : f.Bdd x) (e : HasSt (x/D.n) c) : Rate (wet D f) c := by
  intro v
  refine ⟨x, ?_,e⟩
  unfold wet
  standardize with h
  exact fun i j => h i j 1 v.embedding

lemma rate_of_good (h : f.Good D.n) : Rate (wet D f) (f.cost D.n) :=
  rate_wet D f.bdd_logHouse h.hasSt

lemma rate_mask (p : IPred D.S) : Rate (wet D (Op.mask p)) 0 := by
  simpa using rate_of_good D (Op.good_mask p)

lemma rate_pow (q : Nat.Primes) (x : ℝ) : Rate (wet D (D.pow q x)) x :=
  rate_wet D (Op.bdd_qpow ..) (qLog_hasSt (Fits.large D.S) q x)

variable {D}

lemma Paint.Rate.one : Rate (1 : Paint D) 0 := by
  simpa using rate_of_good D Op.good_one

end OAI.NumberTheory.ShaFiniteness.Arch
